import Lang.Core.Launch


namespace Paralever.Examples.Showcase.TiledMatmul
open Paralever Paralever.Lang Paralever.Lang.ParProg

/-! ## One product, five decompositions

`C = A · B` on 4 × 4 integer matrices, written five ways: one thread per output cell, one thread
per 2 × 2 output tile, the CUDA shape with a shared-memory tile and `__syncthreads()` inside the
tile loop, that same kernel launched from outside at a shape chosen at the call site, and the same
kernel again with a grid-wide barrier in place of the block one.

All five leave the same `C`, and every one of them is proved equal to its own sequential reading.
What differs is which theorem does it:

| way | fork shape | barrier | the proof |
|---|---|---|---|
| 1 `Cellwise` | 16 threads, one output cell each | none | `wfB_tiledMatmulK`, for every size |
| 2 `Blocked` | 4 threads, one 2 × 2 tile each | none | the same theorem, same hypotheses |
| 3 `Shared` | 4 blocks × 4 threads | `syncBlock` | `splitScoped_parSeqEq` |
| 4 `Launched` | written as a function of the coordinate | `syncBlock` | `launchScoped_parSeqEq` |
| 5 `GridWide` | 4 blocks × 4 threads | `syncGrid` | `splitScoped_parSeqEq` |

Ways 1 and 2 need no barrier because every thread reads `A` and `B` out of global memory and writes
only cells it owns — shared reads are what Bernstein's condition admits. Ways 3 to 5 stage a tile
in scratch memory first, so a thread reads cells its block-mates wrote, and the fork is a race
until the barrier is compiled away. Rationale: `docs/threading/loop-barriers.md`. -/

/-! ### The layout

`A` at 0, `B` at 16, `C` at 32, each 4 × 4 in row-major order. Above them, one 2 × 2 scratch tile
of each operand per block — four blocks, so sixteen cells for `As` and sixteen for `Bs`. -/

def aAt  (i j : Nat) : Loc := i * 4 + j
def bAt  (k j : Nat) : Loc := 16 + k * 4 + j
def cAt  (i j : Nat) : Loc := 32 + i * 4 + j
def asAt (b y x : Nat) : Loc := 48 + b * 4 + y * 2 + x
def bsAt (b y x : Nat) : Loc := 64 + b * 4 + y * 2 + x

/-- `A i j = 4i + j + 1` and `B k j = 4k + j + 1`, so the answer below is checked against the sum
rather than against numbers written down by hand. -/
def σ₀ : Loc → Val := fun l =>
  if l < 16 then Val.int (Int.ofNat (l + 1))
  else if l < 32 then Val.int (Int.ofNat (l - 16 + 1))
  else Val.int 0

def heapOf (p : ParProg) : Loc → Val :=
  (runSeq (execSeq p (fun _ => 0)) σ₀).2

/-- `C[i,j] = Σₖ A[i,k] · B[k,j]`, as an ordinary Lean fold. -/
def refC (i j : Nat) : Int :=
  (List.range 4).foldl
    (fun acc k => acc + Int.ofNat (i * 4 + k + 1) * Int.ofNat (k * 4 + j + 1)) 0

/-- Every cell of `C` as the program left it, for reading in the infoview. -/
def readC (p : ParProg) : List (List Int) :=
  (List.range 4).map fun i => (List.range 4).map fun j =>
    match heapOf p (cAt i j) with | .int v => v | _ => 0

/-- The product this file is about. -/
def answer : List (List Int) :=
  (List.range 4).map fun i => (List.range 4).map fun j => refC i j

#guard answer == [[90, 100, 110, 120], [202, 228, 254, 280],
                  [314, 356, 398, 440], [426, 484, 542, 600]]

/-! ## Way 1 — one thread per output cell

The finest grain the shape allows. Threads read overlapping rows of `A` and overlapping columns of
`B`; what is disjoint is the writes, which is Bernstein's condition and not separation. -/

namespace Cellwise

def prog : ParProg := tiledMatmulK 4 1 0 16 32

#guard wfB prog
#guard readC prog == answer

example (ρ : Regs) (σ : State) : ParSeqEq (execPar prog ρ) (execSeq prog ρ) σ :=
  ParProg.par_seq_eq (wfB_tiledMatmulK 4 1 0 16 32 (by decide) (by decide)) ρ σ

end Cellwise

/-! ## Way 2 — one thread per 2 × 2 tile

The same cells, the same values and the same addresses; only the grouping of threads differs. The
fork is a quarter as wide, which is what matters once the cells outnumber the cores.

The theorem is the same theorem, so there is a stronger statement to make than "this program is
fine": the tiling is proved for *every* matrix size and *every* tile size at once, given only that
the three matrices do not overlap. -/

namespace Blocked

def prog : ParProg := tiledMatmulK 4 2 0 16 32

#guard wfB prog
#guard readC prog == answer

example (ρ : Regs) (σ : State) : ParSeqEq (execPar prog ρ) (execSeq prog ρ) σ :=
  ParProg.par_seq_eq (wfB_tiledMatmulK 4 2 0 16 32 (by decide) (by decide)) ρ σ

/-- Every `n`, every tile size, laid out end to end. -/
theorem anySize (n t : Nat) (ρ : Regs) (σ : State) :
    ParSeqEq (execPar (tiledMatmulK n t 0 (n * n) (n * n + n * n)) ρ)
             (execSeq (tiledMatmulK n t 0 (n * n) (n * n + n * n)) ρ) σ :=
  ParProg.par_seq_eq (wfB_tiledMatmulK n t 0 (n * n) (n * n + n * n) (by omega) (by omega)) ρ σ

end Blocked

/-! ## Way 3 — the CUDA shape: a shared tile and `__syncthreads()`

Sixteen threads as four blocks of four. Block `b` owns the 2 × 2 output tile at rows `2(b/2)` and
columns `2(b%2)`; thread `t` of that block owns one cell of it. The `K` loop runs over two tiles,
and each tile is staged in the block's own scratch before it is used.

Two barriers per tile, and for different reasons. The first is read-after-write: nobody may read a
tile cell its block-mate has not written yet. The second is write-after-read: nobody may start
overwriting the tile for the next `K` step while a slow block-mate is still reading the old one.

The accumulator lives in `C` rather than in a register, because a fork hands each thread a copy of
the register file and discards what the thread leaves — so a register written before a barrier and
read after it would be gone. That is the carried-value obligation of `docs/threading/loop-barriers.md`
§ 5, discharged here by giving the carry its own cell. -/

namespace Shared

/-- Thread `t` of block `b` fetches one cell of each operand tile for `K`-step `kt`. -/
def tileLoad (b t kt : Nat) : List ParProg :=
  let bi := b / 2; let bj := b % 2; let ty := t / 2; let tx := t % 2
  [ .load 0 (aAt (2 * bi + ty) (2 * kt + tx)), .store (asAt b ty tx) (.reg 0)
  , .load 0 (bAt (2 * kt + ty) (2 * bj + tx)), .store (bsAt b ty tx) (.reg 0) ]

/-- The tile consumed: row `ty` of the `A` tile against column `tx` of the `B` tile, three of whose
four cells this thread did not write. It writes only its own cell of `C`. -/
def tileMul (b t : Nat) : List ParProg :=
  let bi := b / 2; let bj := b % 2; let ty := t / 2; let tx := t % 2
  [ .load 2 (cAt (2 * bi + ty) (2 * bj + tx))
  , .load 0 (asAt b ty 0), .load 1 (bsAt b 0 tx)
  , .set 2 (.add (.reg 2) (.mul (.reg 0) (.reg 1)))
  , .load 0 (asAt b ty 1), .load 1 (bsAt b 1 tx)
  , .set 2 (.add (.reg 2) (.mul (.reg 0) (.reg 1)))
  , .store (cAt (2 * bi + ty) (2 * bj + tx)) (.reg 2) ]

def thread (b t : Nat) : ParProg :=
  block (tileLoad b t 0 ++ [syncBlock] ++ tileMul b t ++ [syncBlock]
      ++ tileLoad b t 1 ++ [syncBlock] ++ tileMul b t)

def kernel : ParProg := .par ((List.range 16).map (fun i => thread (i / 4) (i % 4)))

/-- Four blocks of four. Scope 1 is the block, so the split keeps the four blocks running alongside
each other and orders the phases only within a block. -/
def dims : List Nat := [4, 4]

def prog : ParProg := splitScoped dims 1 kernel

-- every barrier is in straight-line position, at one scope, with no register crossing it
#guard uniformB 1 kernel

-- as one fork it is a race: the tile a thread reads was written by its block-mates
#guard !wfB kernel

-- split at the block scope, every fork is independent, and no barrier survives
#guard wfB prog
#guard syncAtFreeB prog
#guard (match prog with | .par gs => gs.length | _ => 0) == 4

#guard readC prog == answer

example (ρ : Regs) (σ : State) : ParSeqEq (execPar prog ρ) (execSeq prog ρ) σ :=
  splitScoped_parSeqEq dims 1 kernel (by decide) ρ σ

/-! ### The barrier is load-bearing

Read thread at a time with `syncAt` erased — which is what the unsplit program means to both
interpreters — the same kernel gets every entry of the product wrong. The split does not preserve
that reading; it replaces it, and `docs/threading/loop-barriers.md` § 9 is why that is the right
way round. -/

#guard (List.range 4).all (fun i => (List.range 4).all (fun j =>
  heapOf kernel (cAt i j) != Val.int (refC i j)))

/-! ### And the block wall is real

A thread reaching into a *neighbouring* block's tile is still refused after the split, because the
groups are the outer fork's threads and their footprints then overlap. -/

def strangerThread (b t : Nat) : ParProg :=
  let ty := t / 2; let tx := t % 2
  block (tileLoad b t 0 ++ [syncBlock]
      ++ [ .load 0 (asAt ((b + 1) % 4) ty 0), .load 1 (bsAt b 0 tx)
         , .store (cAt (2 * (b / 2) + ty) (2 * (b % 2) + tx)) (.mul (.reg 0) (.reg 1)) ])

def strangerKernel : ParProg := .par ((List.range 16).map (fun i => strangerThread (i / 4) (i % 4)))

#guard !wfB (splitScoped dims 1 strangerKernel)

end Shared

/-! ## Way 4 — the same kernel, launched from outside

Way 3 writes its own fork out. Here the body is an ordinary function of the thread's coordinate and
the index space is written at the call site, which is what a `<<<grid, block>>>` launch does.
`coordOf` supplies the `blockIdx` / `threadIdx` split and is proved to invert `linBox`, so the
row-major launch order is the one `shares_iff_chunk` assumes when it slices the thread list into
blocks. -/

namespace Launched

/-- `p = [blockIdx, threadIdx]`. The kernel names no grid size. -/
def tile (p : List Nat) : ParProg := Shared.thread (p.getD 0 0) (p.getD 1 0)

def prog : ParProg := launchScoped [4, 4] 1 tile

#guard launchOK [4, 4] 1 tile
#guard syncAtFreeB prog
#guard (match prog with | .par gs => gs.length | _ => 0) == 4
#guard readC prog == answer

example (ρ : Regs) (σ : State) : ParSeqEq (execPar prog ρ) (execSeq prog ρ) σ :=
  launchScoped_parSeqEq [4, 4] 1 tile (by decide) ρ σ

end Launched

/-! ## Way 5 — a grid-wide barrier instead of a block one

`syncAt 0` is `grid.sync()`: every thread of the launch waits, so the split has one group and the
phases are ordered across the whole chip. The answer is the same, and so is the proof — the scope
is a cost decision, not a correctness one. What it costs is the only thing a scoped barrier buys:
with `syncAt 1`, three blocks keep running while the fourth waits; with `syncAt 0`, none do. -/

namespace GridWide

def thread (b t : Nat) : ParProg :=
  block (Shared.tileLoad b t 0 ++ [syncGrid] ++ Shared.tileMul b t ++ [syncGrid]
      ++ Shared.tileLoad b t 1 ++ [syncGrid] ++ Shared.tileMul b t)

def kernel : ParProg := .par ((List.range 16).map (fun i => thread (i / 4) (i % 4)))

def prog : ParProg := splitScoped [4, 4] 0 kernel

#guard uniformB 0 kernel
#guard wfB prog
#guard syncAtFreeB prog

-- one group, where the block barrier gave four
#guard (match prog with | .par gs => gs.length | _ => 0) == 1

#guard readC prog == answer

example (ρ : Regs) (σ : State) : ParSeqEq (execPar prog ρ) (execSeq prog ρ) σ :=
  splitScoped_parSeqEq [4, 4] 0 kernel (by decide) ρ σ

end GridWide

/-! ## All five agree -/

#guard [Cellwise.prog, Blocked.prog, Shared.prog, Launched.prog, GridWide.prog].all
  (fun p => readC p == answer)

#eval readC Shared.prog

end Paralever.Examples.Showcase.TiledMatmul
