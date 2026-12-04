import Lang.Core.Scoped
import Lang.Core.Cuda

/-! # Launching a kernel over an index space

`Lang/Core/Cuda.lean` launches a grid; `Lang/Core/Scoped.lean` compiles a scoped barrier. This file
is the join: the index space is written **at the call site**, the kernel is an ordinary function of
the coordinate, and the barriers inside it are compiled against the shape the call supplies.

```lean
def tile (p : List Nat) : ParProg := …          -- p = [blockIdx, threadIdx]
def prog : ParProg := launchScoped [2, 4] blockScope tile
```

A kernel written this way does not mention its grid, so the same kernel can be launched at another
shape. Rationale: `docs/threading/loop-barriers.md`. -/

namespace Paralever.Lang
open Paralever Paralever.Box

namespace ParProg

/-! ### Barriers by name

The argument of `syncAt` is a *depth* in the launch shape: `0` is the whole space and each step
inward is one level finer. These are the names for the shapes CUDA actually launches — a two-level
`[blocks, threads]` grid, or a three-level `[blocks, warps, lanes]` one. -/

/-- `grid.sync()` — every thread of the launch waits. Degenerates to a join and a re-fork, since
there is only one group. -/
def syncGrid : ParProg := .syncAt 0

/-- `__syncthreads()` — the threads of one block wait; other blocks keep running. The common case,
and the one that makes a scoped barrier different from a join. -/
def syncBlock : ParProg := .syncAt 1

/-- `__syncwarp()` — the lanes of one warp wait. Only meaningful for a three-level launch, where
the lane level has been written out as its own dimension. -/
def syncWarp : ParProg := .syncAt 2

/-! ### Coordinates -/

/-- The coordinate of flat thread `i` in the index space `ns`, outermost level first. The inverse of
`linBox` on the box, which `coordOf_linBox` below proves. -/
def coordOf : List Nat → Nat → List Nat
  | [],      _ => []
  | _ :: ms, i => let g := prodN ms; (i / g) :: coordOf ms (i % g)

/-- A flat index inside the box gives a coordinate inside the box. -/
theorem inBox_coordOf : ∀ (ns : List Nat) (i : Nat), i < prodN ns → InBox ns (coordOf ns i) := by
  intro ns
  induction ns with
  | nil => intro i _; exact trivial
  | cons n ms ih =>
      intro i hi
      -- `i < n * prodN ms` forces both factors positive, which is what the division needs
      have hg : 0 < prodN ms := by
        rcases Nat.eq_zero_or_pos (prodN ms) with h | h
        · simp [prodN, h] at hi
        · exact h
      refine ⟨?_, ih _ (Nat.mod_lt _ hg)⟩
      exact (Nat.div_lt_iff_lt_mul hg).2 (by simpa [prodN, Nat.mul_comm] using hi)

/-- `coordOf` really is `linBox`'s inverse: the digits recombine to the index they came from. -/
theorem coordOf_linBox : ∀ (ns : List Nat) (i : Nat), i < prodN ns → linBox ns (coordOf ns i) = i := by
  intro ns
  induction ns with
  | nil =>
      intro i hi
      have : i = 0 := by simp [prodN] at hi; omega
      simp [linBox, this]
  | cons n ms ih =>
      intro i hi
      have hg : 0 < prodN ms := by
        rcases Nat.eq_zero_or_pos (prodN ms) with h | h
        · simp [prodN, h] at hi
        · exact h
      -- the leading digit times the stride, plus the remainder recovered by the hypothesis
      simp only [coordOf, linBox, ih _ (Nat.mod_lt _ hg)]
      exact Nat.div_add_mod' i (prodN ms)

/-! ### The launch -/

/-- Every thread of the space `ns`, in row-major order, as one fork. The barriers are still in it;
`launchScoped` is what compiles them. -/
def launchBox (ns : List Nat) (kernel : List Nat → ParProg) : ParProg :=
  .par ((List.range (prodN ns)).map (fun i => kernel (coordOf ns i)))

/-- **Launch over `ns`, with the barriers at scope `k` compiled.** The shape lives here, at the
call, and not inside the kernel. -/
def launchScoped (ns : List Nat) (k : Scope) (kernel : List Nat → ParProg) : ParProg :=
  splitScoped ns k (launchBox ns kernel)

/-- The scope of `syncBlock` for a launch whose grid part is `g` levels deep. A two-level
`[blocks, threads]` launch has `g = 1`, which is `syncBlock`'s `1`. -/
abbrev blockScopeOf (g : List Nat) : Scope := g.length

/-- The gate, as one `Bool`: every barrier in straight-line position at scope `k` with no register
crossing it, and every fork of the compiled form independent. -/
def launchOK (ns : List Nat) (k : Scope) (kernel : List Nat → ParProg) : Bool :=
  uniformB k (launchBox ns kernel) && wfB (launchScoped ns k kernel)

/-- **The equivalence for a launched kernel.** The hypothesis is `wfB` on the compiled form and
nothing else: the barrier is gone by the time `par_seq_eq` is asked, so the metatheorem is the one
already proved.

`uniformB` is not a hypothesis here, and that division is deliberate. `wfB` is what makes the
compiled fork *equal* to its sequential reading; `uniformB` is what makes it the right compiled
fork — a barrier under a branch would still split into something, and that something would not mean
the program. `launchOK` bundles both, and is the gate to check with `#guard`. -/
theorem launchScoped_parSeqEq (ns : List Nat) (k : Scope) (kernel : List Nat → ParProg)
    (h : wfB (launchScoped ns k kernel) = true) (ρ : Regs) (σ : State) :
    ParSeqEq (execPar (launchScoped ns k kernel) ρ) (execSeq (launchScoped ns k kernel) ρ) σ :=
  par_seq_eq h ρ σ

end ParProg
end Paralever.Lang
