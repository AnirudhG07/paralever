import Paralever.Threads.Boxed

/-! # The CUDA shape

`boxed` at a grid-then-block index space, with the three levels CUDA names given names so nobody
writes a raw scope depth. The content here is naming, not new laws: every lemma is `rfl` under
`boxed`, and what makes them worth stating is that `blockScope` is `g.length` for *this* `g`, which
is the one thing a caller can get wrong. Rationale: `docs/threading/thread-model.md` § 3.
-/

namespace Paralever

open Paralever.Box

/-- **A grid of blocks.** `g` is the grid shape and `b` the block shape, so a coordinate is the
block's index followed by the thread's index inside it. -/
@[instance_reducible]
def cuda (g b : List Nat) : ThreadModel := boxed (g ++ b)

/-- `grid.sync()` — cooperative groups. -/
abbrev gridScope : Scope := 0

/-- `__syncthreads()`: the threads of one block. -/
abbrev blockScope (g : List Nat) : Scope := g.length

/-- The bottom scope, where a group is one thread. -/
abbrev threadScope (g b : List Nat) : Scope := (g ++ b).length

/-- `blockIdx` — the grid half of a coordinate. -/
abbrev blockIdx (g : List Nat) (p : Tid) : List Nat := p.take g.length

/-- `threadIdx` — the block half. -/
abbrev threadIdx (g : List Nat) (p : Tid) : List Nat := p.drop g.length

/-- A coordinate is its two halves. -/
theorem blockIdx_append_threadIdx (g : List Nat) (p : Tid) :
    blockIdx g p ++ threadIdx g p = p := List.take_append_drop _ _

/-- **`__syncthreads()` is scope `g.length`**: it stops exactly the threads whose `blockIdx` agrees. -/
theorem shares_blockScope (g b : List Nat) {p q : Tid} :
    (cuda g b).Shares (blockScope g) p q ↔ blockIdx g p = blockIdx g q := Iff.rfl

/-- **`grid.sync()` is scope `0`**, which groups the whole index space. -/
theorem shares_gridScope (g b : List Nat) {p q : Tid} :
    (cuda g b).Shares gridScope p q := rfl

/-- `globalTid`, the flattened coordinate, is injective on the index space — so a per-thread cell
addressed by it collides with no other thread's. -/
theorem globalTid_inj (g b : List Nat) {p q : Tid}
    (hp : InBox (g ++ b) p) (hq : InBox (g ++ b) q) (h : linBox (g ++ b) p = linBox (g ++ b) q) :
    p = q := linBox_inj _ p q hp hq h

/-! ### Warps

A warp is not a grouping the class is missing — it is the lane level written as two levels. A block
of `n` lanes with warp width `w` is the block shape `[n / w, w]`, and the scope between block and
thread is then `__syncwarp()`. Nothing about `cuda` changes.
-- ref: Lustig, Sahasrabuddhe & Giroux, ASPLOS 2019 (scoped synchronization on real hardware) -/

/-- A block of `n` lanes split into warps of `w`. -/
abbrev warpedBlock (n w : Nat) : List Nat := [n / w, w]

/-- `__syncwarp()`: one level finer than the block. -/
abbrev warpScope (g : List Nat) : Scope := g.length + 1

/-- Under `warpedBlock`, the warp scope groups threads of one block whose warp index agrees. -/
theorem shares_warpScope (g : List Nat) (n w : Nat) {p q : Tid} :
    (cuda g (warpedBlock n w)).Shares (warpScope g) p q ↔
      p.take (g.length + 1) = q.take (g.length + 1) := Iff.rfl

end Paralever
