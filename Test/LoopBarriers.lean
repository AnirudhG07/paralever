import Lang.Core.Scoped

/-! # Barriers inside a tile loop, end to end

The two acceptance cases for `docs/threading/loop-barriers.md`. First `C = A · B` computed by
blocks over a shared tile, with a barrier on each side of the tile's use; then the attention shape,
which carries three values across every barrier and is the case that falsified the first version of
that design. Two barriers per tile are needed and
for different reasons — one so nobody reads a tile element its neighbour has not written, one so
nobody overwrites a tile element its neighbour is still reading.

The tile loop is written out, which is what the front end does to a bounded `for` today. The
accumulator lives in `C` rather than in a register, because a fork restores the pre-fork register
file: that is the carried-value obligation of `loop-barriers.md` § 5, discharged here by hand so
the shape can be gated before the syntax for it exists. -/

namespace Paralever.Test.LoopBarriers

open Paralever Paralever.Lang Paralever.Lang.ParProg

/-! ### The problem, and where it sits in the heap

`A` is 4×4, `B` is 4×2, `C` is 4×2, so `K = 4` is two tiles of width two. Eight threads: two
blocks of four, block `b` taking rows `2b` and `2b+1`. Each block has its own `As` and `Bs`
scratch, which is why the groups stay independent of each other. -/

private def aAt  (i j : Nat) : Loc := i * 4 + j            -- A : 4 × 4, at 0
private def bAt  (k j : Nat) : Loc := 16 + k * 2 + j       -- B : 4 × 2, at 16
private def cAt  (i j : Nat) : Loc := 24 + i * 2 + j       -- C : 4 × 2, at 24
private def asAt (b y x : Nat) : Loc := 32 + b * 4 + y * 2 + x   -- per-block tile of A
private def bsAt (b y x : Nat) : Loc := 40 + b * 4 + y * 2 + x   -- per-block tile of B

/-- Thread `(b, y, x)` loads its one element of each tile. Every thread writes exactly one cell of
`As` and one of `Bs`, so the phase is independent; the `A` and `B` reads may overlap, which
Bernstein allows. -/
private def loadPhase (b y x kt : Nat) : List ParProg :=
  [ .load 0 (aAt (2 * b + y) (2 * kt + x)), .store (asAt b y x) (.reg 0)
  , .load 0 (bAt (2 * kt + y) x),           .store (bsAt b y x) (.reg 0) ]

/-- The tile consumed: thread `(b, y, x)` reads row `y` of `As` and column `x` of `Bs`, both
written by *other* threads of its block — the reason the barrier is there. It writes only its own
cell of `C`, which is also where its accumulator lives. -/
private def mulPhase (b y x : Nat) : List ParProg :=
  [ .load 2 (cAt (2 * b + y) x)
  , .load 0 (asAt b y 0), .load 1 (bsAt b 0 x)
  , .set 2 (.add (.reg 2) (.mul (.reg 0) (.reg 1)))
  , .load 0 (asAt b y 1), .load 1 (bsAt b 1 x)
  , .set 2 (.add (.reg 2) (.mul (.reg 0) (.reg 1)))
  , .store (cAt (2 * b + y) x) (.reg 2) ]

/-- Two tiles, four phases, three barriers. The middle barrier is the write-after-read one: without
it a fast thread's `As` store for tile 1 can land on a cell a slow thread is still reading. -/
private def thread (b y x : Nat) : ParProg :=
  block (loadPhase b y x 0 ++ [.syncAt 1] ++ mulPhase b y x ++ [.syncAt 1]
      ++ loadPhase b y x 1 ++ [.syncAt 1] ++ mulPhase b y x)

private def kernel : ParProg :=
  .par ((List.range 8).map (fun i => thread (i / 4) (i % 4 / 2) (i % 2)))

/-- Two blocks of four. Scope 1 is the block, so the split keeps the two blocks running alongside
each other and orders the phases only within a block. -/
private def dims : List Nat := [2, 4]

private def split : ParProg := splitScoped dims 1 kernel

/-! ### What the gate says -/

-- every barrier is in straight-line position, at one scope, with no register crossing it
#guard uniformB 1 kernel

-- as one fork it is a race: the tile a thread reads was written by its block-mates
#guard !wfB kernel

-- split at the block scope, every fork is independent
#guard wfB split

-- and no barrier survives into the compiled form
#guard syncAtFreeB split

-- two groups, four phases each
#guard (match split with | .par gs => gs.length | _ => 0) == 2

/-- The equivalence, with no hypothesis beyond `wfB` on the split. -/
example (ρ : Regs) (σ : State) :
    ParSeqEq (execPar split ρ) (execSeq split ρ) σ :=
  splitScoped_parSeqEq dims 1 kernel (by decide) ρ σ

/-! ### And it computes the product

`A i j = 4i + j + 1` and `B k j = 2k + j + 1`, so the answer is checked against the sum rather than
against numbers written down by hand. -/

private def σ₀ : Loc → Val := fun l =>
  if l < 16 then Val.int (Int.ofNat (l + 1))
  else if l < 24 then Val.int (Int.ofNat (l - 16 + 1))
  else Val.int 0

private def heapOf (p : ParProg) : Loc → Val :=
  (runSeq (execSeq p (fun _ => 0)) σ₀).2

private def refC (i j : Nat) : Int :=
  (List.range 4).foldl
    (fun acc k => acc + Int.ofNat (i * 4 + k + 1) * Int.ofNat (k * 2 + j + 1)) 0

#guard (List.range 4).all (fun i => (List.range 2).all (fun j =>
  heapOf split (cAt i j) == Val.int (refC i j)))

/-! The barrier is load-bearing, and this is the witness. Read thread at a time with `syncAt`
erased — which is what the unsplit program means to both interpreters — the same kernel computes
`[[16, 24], [60, 172], [64, 88], [140, 364]]` against the product's
`[[50, 60], [114, 140], [178, 220], [242, 300]]`. Every entry is wrong. The split does not preserve
that reading; it replaces it, and `docs/threading/loop-barriers.md` § 9 is why that is the right
way round. -/
#guard (List.range 4).all (fun i => (List.range 2).all (fun j =>
  heapOf kernel (cAt i j) != Val.int (refC i j)))

/-! ### The negative twin

A thread reading the *other* block's tile is still refused after the split, because the groups are
the outer fork's threads and their footprints then overlap. -/

private def strangerMul (b y x : Nat) : List ParProg :=
  [ .load 2 (cAt (2 * b + y) x)
  , .load 0 (asAt (1 - b) y 0), .load 1 (bsAt b 0 x)
  , .set 2 (.add (.reg 2) (.mul (.reg 0) (.reg 1)))
  , .store (cAt (2 * b + y) x) (.reg 2) ]

private def strangerThread (b y x : Nat) : ParProg :=
  block (loadPhase b y x 0 ++ [.syncAt 1] ++ strangerMul b y x)

private def strangerKernel : ParProg :=
  .par ((List.range 8).map (fun i => strangerThread (i / 4) (i % 4 / 2) (i % 2)))

#guard !wfB (splitScoped dims 1 strangerKernel)


/-! ## The attention shape

Tiled matmul carries one value across a barrier. The streaming-softmax loop of FlashAttention
carries three — a running maximum, a running sum, and the output accumulator — and its rescale
couples two of them, which is what makes "spill the accumulator to memory" an inadequate answer in
general and what forced carried values into the design.

Integers have no `exp`, so this is the shape and not the arithmetic: `max` for the running maximum,
`s - m` for the shift that `exp (s - m)` performs, and the accumulator rescaled by the shift in the
maximum. What is faithful is the dependence structure — three values crossing every barrier, a
rescale reading both the old and the new maximum, and a tile every thread of the block reads but
only one thread of the block wrote.

One query row per thread: thread `(b, t)` owns query `2b + t`. The key/value tile is loaded
cooperatively, so each thread reads tile entries its block-mate wrote. -- ref: Dao et al.,
*FlashAttention*, NeurIPS 2022 -/

namespace Attn

private def qAt   (i : Nat) : Loc := i                  -- Q : 4
private def kAt   (i : Nat) : Loc := 4 + i              -- K : 4
private def vAt   (i : Nat) : Loc := 8 + i              -- V : 4
private def ksAt  (b i : Nat) : Loc := 12 + b * 2 + i   -- per-block key tile
private def vsAt  (b i : Nat) : Loc := 16 + b * 2 + i   -- per-block value tile
private def mAt   (b t : Nat) : Loc := 20 + b * 2 + t   -- carried: running maximum
private def lAt   (b t : Nat) : Loc := 24 + b * 2 + t   -- carried: running sum
private def accAt (b t : Nat) : Loc := 28 + b * 2 + t   -- carried: output accumulator

/-- Thread `t` of block `b` fetches entry `t` of this tile. -/
private def loadTile (b t kt : Nat) : List ParProg :=
  [ .load 0 (kAt (2 * kt + t)), .store (ksAt b t) (.reg 0)
  , .load 0 (vAt (2 * kt + t)), .store (vsAt b t) (.reg 0) ]

/-- The streaming update. Reads the whole tile — both entries, one of them written by the other
thread — and the three carried cells; writes the three carried cells back. -/
private def stream (b t : Nat) : List ParProg :=
  [ .load 0 (qAt (2 * b + t))
  , .load 1 (ksAt b 0), .set 1 (.mul (.reg 0) (.reg 1))          -- s₀
  , .load 2 (ksAt b 1), .set 2 (.mul (.reg 0) (.reg 2))          -- s₁
  , .load 3 (mAt b t)                                             -- the old maximum
  , .set 4 (.max (.max (.reg 1) (.reg 2)) (.reg 3))               -- the new one
  , .load 5 (lAt b t)
  , .set 5 (.add (.reg 5) (.add (.sub (.reg 1) (.reg 4)) (.sub (.reg 2) (.reg 4))))
  , .store (lAt b t) (.reg 5)
  , .load 6 (accAt b t)
  , .set 6 (.add (.reg 6) (.sub (.reg 3) (.reg 4)))               -- rescale by the shift
  , .load 7 (vsAt b 0), .set 6 (.add (.reg 6) (.mul (.sub (.reg 1) (.reg 4)) (.reg 7)))
  , .load 7 (vsAt b 1), .set 6 (.add (.reg 6) (.mul (.sub (.reg 2) (.reg 4)) (.reg 7)))
  , .store (accAt b t) (.reg 6)
  , .store (mAt b t) (.reg 4) ]

private def thread (b t : Nat) : ParProg :=
  block (loadTile b t 0 ++ [.syncAt 1] ++ stream b t ++ [.syncAt 1]
      ++ loadTile b t 1 ++ [.syncAt 1] ++ stream b t)

private def kernel : ParProg :=
  .par ((List.range 4).map (fun i => thread (i / 2) (i % 2)))

private def dims : List Nat := [2, 2]

private def split : ParProg := splitScoped dims 1 kernel

#guard uniformB 1 kernel
#guard !wfB kernel
#guard wfB split
#guard syncAtFreeB split
#guard (match split with | .par gs => gs.length | _ => 0) == 2

example (ρ : Regs) (σ : State) :
    ParSeqEq (execPar split ρ) (execSeq split ρ) σ :=
  splitScoped_parSeqEq dims 1 kernel (by decide) ρ σ

/-! The answer is checked against the same recurrence written as an ordinary Lean fold, so the
kernel is compared with the algorithm rather than with numbers put down by hand. -/

private def σ₀ : Loc → Val := fun l =>
  if l < 4 then Val.int (Int.ofNat (l + 1))
  else if l < 8 then Val.int (Int.ofNat (l - 4 + 1))
  else if l < 12 then Val.int (Int.ofNat (l - 8 + 1))
  else Val.int 0

private def heapOf (p : ParProg) : Loc → Val :=
  (runSeq (execSeq p (fun _ => 0)) σ₀).2

/-- One tile of the recurrence, on the carried triple. -/
private def step (q : Int) (kt : Nat) : Int × Int × Int → Int × Int × Int
  | (m, l, acc) =>
    let k₀ : Int := Int.ofNat (2 * kt + 1); let k₁ : Int := Int.ofNat (2 * kt + 2)
    let s₀ := q * k₀; let s₁ := q * k₁
    let m' := max (max s₀ s₁) m
    (m', l + (s₀ - m') + (s₁ - m'),
      acc + (m - m') + (s₀ - m') * k₀ + (s₁ - m') * k₁)

private def refTriple (q : Int) : Int × Int × Int :=
  step q 1 (step q 0 (0, 0, 0))

#guard (List.range 4).all (fun i =>
  let b := i / 2; let t := i % 2
  let r := refTriple (Int.ofNat (i + 1))
  heapOf split (mAt b t) == Val.int r.1
    && heapOf split (lAt b t) == Val.int r.2.1
    && heapOf split (accAt b t) == Val.int r.2.2)

/-! And the barrier is load-bearing here too: erased, the accumulator is wrong for every query. -/
#guard (List.range 4).all (fun i =>
  heapOf kernel (accAt (i / 2) (i % 2)) != Val.int (refTriple (Int.ofNat (i + 1))).2.2)

end Attn

end Paralever.Test.LoopBarriers
