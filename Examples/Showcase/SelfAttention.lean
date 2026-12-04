import Lang.Core.Launch


namespace Paralever.Examples.Showcase.SelfAttention
open Paralever Paralever.Lang Paralever.Lang.ParProg

/-! ## Single-head self-attention, four decompositions

Four tokens, two channels each. For every query `i`,

```text
w i j   = Q[i] · K[j]                 the attention weight of key j
L i     = Σⱼ w i j                    the normalizer
O[i,c]  = (Σⱼ w i j · V[j,c]) / L i   the attended output
```

which is attention with the softmax replaced by the raw weights, because `exp` has no image in the
integers. What survives the replacement is everything this project is about: the all-to-all
dependence of a query on every key, a normalizer carried alongside the accumulator, and the tiling
that keeps the `N × N` score matrix off the heap.

Four ways to compute it, all leaving the same `O` and `L`:

| way | fork shape | scratch | barrier | the proof |
|---|---|---|---|---|
| 1 `Materialized` | 16 then 4 threads | `S`, the `N × N` scores | `synchronize` | `wfB` on each fork |
| 2 `Fused` | 4 threads, one query each | none | none | `wfB`, one fork |
| 3 `PerChannel` | 8 threads, one output cell each | none | none | `wfB`, weights recomputed |
| 4 `Flash` | 2 blocks × 2 threads, tiled over keys | a `K`/`V` tile per block | `syncAt 1` | `launchScoped_parSeqEq` |

Way 1 is the textbook formula and the one that does not scale: `S` costs `N²` cells. Way 4 is the
fix FlashAttention makes — stream the keys in tiles and carry the running accumulator and
normalizer from tile to tile — and it is the only one of the four that needs a barrier, because its
tile is written cooperatively by the threads that then read it.
-- ref: Dao et al., *FlashAttention*, NeurIPS 2022; `docs/threading/loop-barriers.md` -/

/-! ### The layout

`Q`, `K`, `V` are 4 × 2 and read-only. `O` is 4 × 2 and `L` is 4; both start at zero and both are
where the accumulators live, which is what lets a carried value cross a barrier (a fork hands each
thread a copy of the register file and discards what the thread leaves, so a register cannot). -/

def qAt (i c : Nat) : Loc := i * 2 + c
def kAt (j c : Nat) : Loc := 8 + j * 2 + c
def vAt (j c : Nat) : Loc := 16 + j * 2 + c
def sAt (i j : Nat) : Loc := 24 + i * 4 + j          -- the score matrix, way 1 only
def oAt (i c : Nat) : Loc := 40 + i * 2 + c
def lAt (i : Nat)   : Loc := 48 + i
def ksAt (b j c : Nat) : Loc := 52 + b * 4 + j * 2 + c   -- per-block key tile, way 4
def vsAt (b j c : Nat) : Loc := 60 + b * 4 + j * 2 + c   -- per-block value tile, way 4

/-! ### The input

A query and a key both turn through the plane as their index grows, so no two queries attend alike:
query 0 weights the first key hardest, at `33` against `12`, and query 3 the last, at `18` against
`12`. The values are scaled by a hundred because there is no `exp` and no float here — an attended
output is a weighted average of the values, and an average of small integers truncates onto the
same answer for every query, which would make the gates below agree for the wrong reason. -/

def qv (i c : Nat) : Int := if c = 0 then Int.ofNat (i + 1) else Int.ofNat (2 * (4 - i))
def kv (j c : Nat) : Int := if c = 0 then Int.ofNat (j + 1) else Int.ofNat (4 - j)
def vv (j c : Nat) : Int := Int.ofNat (100 * (2 * j + c + 1))

/-- `Q`, `K` and `V` are the three value functions laid out row-major; everything else starts at
zero, `O` and `L` included. -/
def σ₀ : Loc → Val := fun l =>
  if l < 8 then Val.int (qv (l / 2) (l % 2))
  else if l < 16 then Val.int (kv ((l - 8) / 2) ((l - 8) % 2))
  else if l < 24 then Val.int (vv ((l - 16) / 2) ((l - 16) % 2))
  else Val.int 0

def heapOf (p : ParProg) : Loc → Val :=
  (runSeq (execSeq p (fun _ => 0)) σ₀).2

/-! ### The specification, as an ordinary fold

Nothing below is compared against numbers written down by hand: the reference is the formula, read
off the same three value functions the heap is built from. -/

def weight (i j : Nat) : Int := qv i 0 * kv j 0 + qv i 1 * kv j 1

def refL (i : Nat) : Int :=
  (List.range 4).foldl (fun acc j => acc + weight i j) 0

def refO (i c : Nat) : Int :=
  (List.range 4).foldl (fun acc j => acc + weight i j * vv j c) 0 / refL i

/-- `O` and `L` as the program left them. -/
def readOut (p : ParProg) : List (List Int) × List Int :=
  let ival : Val → Int := fun v => match v with | .int x => x | _ => 0
  ( (List.range 4).map fun i => (List.range 2).map fun c => ival (heapOf p (oAt i c))
  , (List.range 4).map fun i => ival (heapOf p (lAt i)) )

def answer : List (List Int) × List Int :=
  ( (List.range 4).map fun i => (List.range 2).map fun c => refO i c
  , (List.range 4).map fun i => refL i )

#guard answer == ([[322, 422], [350, 450], [385, 485], [433, 533]], [90, 80, 70, 60])

/-! ## Way 1 — materialize the scores

`S := Q Kᵀ`, a host-side barrier, then `O := (S V) / rowsum S`. Sixteen threads for the first fork
and four for the second, and the second reads what the first wrote — which is safe because they are
*different forks*, not two halves of one. The cost is `S` itself: `N²` cells, which is the reason
this formula is not how attention is implemented. -/

namespace Materialized

def score (i j : Nat) : ParProg :=
  block
    [ .load 0 (qAt i 0), .load 1 (kAt j 0), .set 2 (.mul (.reg 0) (.reg 1))
    , .load 0 (qAt i 1), .load 1 (kAt j 1), .set 2 (.add (.reg 2) (.mul (.reg 0) (.reg 1)))
    , .store (sAt i j) (.reg 2) ]

def combine (i : Nat) : ParProg :=
  block
    ([ .set 5 (.lit 0), .set 6 (.lit 0), .set 7 (.lit 0) ]
      ++ (List.range 4).flatMap (fun j =>
          [ .load 2 (sAt i j), .set 5 (.add (.reg 5) (.reg 2))
          , .load 4 (vAt j 0), .set 6 (.add (.reg 6) (.mul (.reg 2) (.reg 4)))
          , .load 4 (vAt j 1), .set 7 (.add (.reg 7) (.mul (.reg 2) (.reg 4))) ])
      ++ [ .store (lAt i) (.reg 5)
         , .store (oAt i 0) (.div (.reg 6) (.reg 5))
         , .store (oAt i 1) (.div (.reg 7) (.reg 5)) ])

def prog : ParProg :=
  block
    [ .par ((List.range 16).map (fun n => score (n / 4) (n % 4)))
    , .synchronize
    , .par ((List.range 4).map combine) ]

#guard wfB prog
#guard readOut prog == answer

example (ρ : Regs) (σ : State) : ParSeqEq (execPar prog ρ) (execSeq prog ρ) σ :=
  ParProg.par_seq_eq (by decide) ρ σ

end Materialized

/-! ## Way 2 — one thread per query, fused

The same arithmetic with the scores never written down: each thread keeps the weight, the
normalizer and both accumulators in registers for the whole row. One fork, no scratch, no barrier.

Every thread reads all of `K` and all of `V`. That total overlap is exactly what Bernstein's
condition admits and what a separating conjunction would refuse — the writes are disjoint, and
nothing else has to be. -/

namespace Fused

def row (i : Nat) : ParProg :=
  block
    ([ .load 0 (qAt i 0), .load 1 (qAt i 1)
     , .set 5 (.lit 0), .set 6 (.lit 0), .set 7 (.lit 0) ]
      ++ (List.range 4).flatMap (fun j =>
          [ .load 2 (kAt j 0), .set 2 (.mul (.reg 0) (.reg 2))
          , .load 4 (kAt j 1), .set 2 (.add (.reg 2) (.mul (.reg 1) (.reg 4)))
          , .set 5 (.add (.reg 5) (.reg 2))
          , .load 4 (vAt j 0), .set 6 (.add (.reg 6) (.mul (.reg 2) (.reg 4)))
          , .load 4 (vAt j 1), .set 7 (.add (.reg 7) (.mul (.reg 2) (.reg 4))) ])
      ++ [ .store (lAt i) (.reg 5)
         , .store (oAt i 0) (.div (.reg 6) (.reg 5))
         , .store (oAt i 1) (.div (.reg 7) (.reg 5)) ])

def prog : ParProg := .par ((List.range 4).map row)

#guard wfB prog
#guard readOut prog == answer

example (ρ : Regs) (σ : State) : ParSeqEq (execPar prog ρ) (execSeq prog ρ) σ :=
  ParProg.par_seq_eq (by decide) ρ σ

end Fused

/-! ## Way 3 — one thread per output cell

Eight threads, each owning one cell of `O`. Both threads of a query compute that query's four
weights, so the weights are computed twice — the trade a finer fork makes. The normalizer is
written by the channel-0 thread alone, which is the whole of what keeps the fork independent. -/

namespace PerChannel

def lane (i c : Nat) : ParProg :=
  block
    ([ .load 0 (qAt i 0), .load 1 (qAt i 1), .set 5 (.lit 0), .set 6 (.lit 0) ]
      ++ (List.range 4).flatMap (fun j =>
          [ .load 2 (kAt j 0), .set 2 (.mul (.reg 0) (.reg 2))
          , .load 4 (kAt j 1), .set 2 (.add (.reg 2) (.mul (.reg 1) (.reg 4)))
          , .set 5 (.add (.reg 5) (.reg 2))
          , .load 4 (vAt j c), .set 6 (.add (.reg 6) (.mul (.reg 2) (.reg 4))) ])
      ++ [ .store (oAt i c) (.div (.reg 6) (.reg 5)) ]
      ++ (if c == 0 then [ .store (lAt i) (.reg 5) ] else []))

def prog : ParProg := .par ((List.range 8).map (fun n => lane (n / 2) (n % 2)))

#guard wfB prog
#guard readOut prog == answer

example (ρ : Regs) (σ : State) : ParSeqEq (execPar prog ρ) (execSeq prog ρ) σ :=
  ParProg.par_seq_eq (by decide) ρ σ

/-- Let both threads of a query write the normalizer — the obvious way to write this kernel, and
the wrong one — and the check refuses the fork. Two threads writing one cell is a race whatever
value they write, and this one would even write the same value. -/
def racyLane (i c : Nat) : ParProg :=
  block
    ([ .load 0 (qAt i 0), .load 1 (qAt i 1), .set 5 (.lit 0), .set 6 (.lit 0) ]
      ++ (List.range 4).flatMap (fun j =>
          [ .load 2 (kAt j 0), .set 2 (.mul (.reg 0) (.reg 2))
          , .load 4 (kAt j 1), .set 2 (.add (.reg 2) (.mul (.reg 1) (.reg 4)))
          , .set 5 (.add (.reg 5) (.reg 2))
          , .load 4 (vAt j c), .set 6 (.add (.reg 6) (.mul (.reg 2) (.reg 4))) ])
      ++ [ .store (oAt i c) (.div (.reg 6) (.reg 5)), .store (lAt i) (.reg 5) ])

#guard !wfB (.par ((List.range 8).map (fun n => racyLane (n / 2) (n % 2))))

end PerChannel

/-! ## Way 4 — tiled over keys, FlashAttention's shape

Two blocks of two threads; block `b` owns queries `2b` and `2b+1`. The keys are streamed in tiles
of two: the block stages one tile of `K` and `V` in its own scratch, every thread consumes the
whole tile, and then the scratch is reused for the next tile. `S` never exists.

Three values cross every barrier — the accumulator for each channel and the normalizer — and each
of them lives in the cell it will finally occupy, one cell per thread. That is the carried-value
obligation of `docs/threading/loop-barriers.md` § 5, and it is discharged by addressing alone:
after the launch is written out, each thread's carried cell is a distinct literal address, so the
footprint check decides the separation with nothing new to prove.

The real FlashAttention carries a running maximum as well and rescales the accumulator whenever it
moves, which is what makes the softmax numerically safe. There is no `exp` here to need it, so what
this kernel reproduces is the tiling and the carry, not the rescale. -/

namespace Flash

/-- Thread `t` of block `b` fetches key and value `2·kt + t` of the stream into the block's tile. -/
def loadTile (b t kt : Nat) : List ParProg :=
  let j := 2 * kt + t
  [ .load 0 (kAt j 0), .store (ksAt b t 0) (.reg 0)
  , .load 0 (kAt j 1), .store (ksAt b t 1) (.reg 0)
  , .load 0 (vAt j 0), .store (vsAt b t 0) (.reg 0)
  , .load 0 (vAt j 1), .store (vsAt b t 1) (.reg 0) ]

/-- The tile consumed. Half of what this thread reads was written by its block-mate, which is why
the barrier is there; the three cells it updates are its own, which is why the fork is independent
once the barrier has been compiled. -/
def stream (b t : Nat) : List ParProg :=
  let i := 2 * b + t
  [ .load 0 (qAt i 0), .load 1 (qAt i 1)
  , .load 2 (ksAt b 0 0), .set 2 (.mul (.reg 0) (.reg 2))
  , .load 4 (ksAt b 0 1), .set 2 (.add (.reg 2) (.mul (.reg 1) (.reg 4)))     -- w for key 0
  , .load 3 (ksAt b 1 0), .set 3 (.mul (.reg 0) (.reg 3))
  , .load 4 (ksAt b 1 1), .set 3 (.add (.reg 3) (.mul (.reg 1) (.reg 4)))     -- w for key 1
  , .load 5 (lAt i), .set 5 (.add (.reg 5) (.add (.reg 2) (.reg 3)))
  , .store (lAt i) (.reg 5)
  , .load 5 (oAt i 0)
  , .load 4 (vsAt b 0 0), .set 5 (.add (.reg 5) (.mul (.reg 2) (.reg 4)))
  , .load 4 (vsAt b 1 0), .set 5 (.add (.reg 5) (.mul (.reg 3) (.reg 4)))
  , .store (oAt i 0) (.reg 5)
  , .load 5 (oAt i 1)
  , .load 4 (vsAt b 0 1), .set 5 (.add (.reg 5) (.mul (.reg 2) (.reg 4)))
  , .load 4 (vsAt b 1 1), .set 5 (.add (.reg 5) (.mul (.reg 3) (.reg 4)))
  , .store (oAt i 1) (.reg 5) ]

/-- The division by the normalizer, once the last tile is in. Every cell it touches belongs to the
thread, so it needs no barrier in front of it. -/
def normalize (b t : Nat) : List ParProg :=
  let i := 2 * b + t
  [ .load 0 (lAt i)
  , .load 1 (oAt i 0), .store (oAt i 0) (.div (.reg 1) (.reg 0))
  , .load 1 (oAt i 1), .store (oAt i 1) (.div (.reg 1) (.reg 0)) ]

/-- `p = [blockIdx, threadIdx]`: the kernel names no grid size, so the shape lives at the call. -/
def tile (p : List Nat) : ParProg :=
  let b := p.getD 0 0; let t := p.getD 1 0
  block (loadTile b t 0 ++ [syncBlock] ++ stream b t ++ [syncBlock]
      ++ loadTile b t 1 ++ [syncBlock] ++ stream b t ++ normalize b t)

def dims : List Nat := [2, 2]

def kernel : ParProg := launchBox dims tile
def prog : ParProg := launchScoped dims 1 tile

-- every barrier is in straight-line position, at the block scope, with no register crossing it
#guard uniformB 1 kernel

-- as one fork it is a race: the tile a thread reads was written by its block-mate
#guard !wfB kernel

-- launched at the block scope it passes both halves of the gate, and no barrier survives
#guard launchOK dims 1 tile
#guard syncAtFreeB prog
#guard (match prog with | .par gs => gs.length | _ => 0) == 2

#guard readOut prog == answer

example (ρ : Regs) (σ : State) : ParSeqEq (execPar prog ρ) (execSeq prog ρ) σ :=
  launchScoped_parSeqEq dims 1 tile (by decide) ρ σ

/-! Erase the barrier — which is what the unsplit program means to both interpreters — and every
one of the twelve numbers comes out wrong: `([[246, 346], [477, 577], [288, 388], [512, 612]],
[52, 72, 36, 64])`. The split does not preserve that reading; it replaces it, and
`docs/threading/loop-barriers.md` § 9 is why that is the right way round. -/
#guard (List.range 4).all (fun i => heapOf kernel (lAt i) != Val.int (refL i))
#guard (List.range 4).all (fun i => (List.range 2).all (fun c =>
  heapOf kernel (oAt i c) != Val.int (refO i c)))

/-! Reach into the neighbouring block's tile and the split is refused, because the groups are the
outer fork's threads and their footprints then overlap. -/
def strangerTile (p : List Nat) : ParProg :=
  let b := p.getD 0 0; let t := p.getD 1 0
  block (loadTile b t 0 ++ [syncBlock]
      ++ [ .load 0 (ksAt (1 - b) t 0), .store (oAt (2 * b + t) 0) (.reg 0) ])

#guard !wfB (launchScoped dims 1 strangerTile)

end Flash

/-! ## All four agree -/

#guard [Materialized.prog, Fused.prog, PerChannel.prog, Flash.prog].all
  (fun p => readOut p == answer)

#eval readOut Flash.prog

end Paralever.Examples.Showcase.SelfAttention
