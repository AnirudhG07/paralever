import Paralever.Threads.Default
import Lang.Core.Scoped

/-! # Executable checks for the thread model

Four things are gated here: that `unthreaded` groups nothing, that each instance's laws hold and its
`sharesB` decides both ways, that the choice of model changes the *grouping* and not the laws, and
that each of `ThreadSound`'s five conjuncts is independent of the other four. `decide`/`rfl` only.
Rationale: `docs/threading/thread-model.md`. -/

namespace Paralever.Test.Threads

open Paralever Paralever.Box ThreadModel

abbrev d2 : List Nat := [2, 2]

/-! ### Conservativity: the registered default groups nothing

`unthreaded` is `boxed []`, where scope `0` is at once the whole space and the single thread. -/

example : unthreaded.dims = [] := rfl
example {p q : Tid} : unthreaded.Shares 0 p q := rfl

/-! ### `sharesB` decides, both ways -/

#guard (boxed d2).sharesB 1 [0, 1] [0, 7]
#guard !(boxed d2).sharesB 1 [0, 1] [1, 1]
#guard (boxed d2).sharesB 0 [0, 1] [1, 1]
#guard !(boxed d2).sharesB 2 [0, 1] [0, 0]

#guard (cuda [2] [2]).sharesB (blockScope [2]) [1, 0] [1, 1]
#guard !(cuda [2] [2]).sharesB (blockScope [2]) [0, 0] [1, 0]

/-! ### The laws hold at each instance

`threadSound` reads them straight off the fields, so this is the whole obligation. -/

example : ThreadSound (boxed d2).dims (boxed d2).Shares := @threadSound (boxed d2)
example : ThreadSound (cuda [2] [2]).dims (cuda [2] [2]).Shares := @threadSound (cuda [2] [2])
example : ThreadSound (coarse d2).dims (coarse d2).Shares := @threadSound (coarse d2)

/-! ### Precision: one pair, two answers

`coarse` groups at scope `1` what `boxed` separates. Both are sound; only one is precise, which is
why the barrier split may consult a model but may not depend on which one is registered. -/

#guard !(boxed d2).sharesB 1 [0, 0] [1, 0]
#guard (coarse d2).sharesB 1 [0, 0] [1, 0]

/-- `boxed` is a prefix model; `coarse` is not, so `Prefixed` is a real restriction. -/
example : ¬ (∀ {k : Scope} {p q : Tid}, (coarse d2).Shares k p q ↔ p.take k = q.take k) := by
  intro h
  have : ([0, 0] : Tid).take 1 = ([1, 0] : Tid).take 1 :=
    (h (k := 1) (p := [0, 0]) (q := [1, 0])).1 trivial
  simp at this

/-! ### Anti-vacuity: each conjunct is independent of the other four

For each law, a grouping on `d2` that satisfies the rest and fails that one. `t1` and `t2` sit
outside the box, so a grouping may relate them without disturbing `shares_bot`. -/

abbrev t0 : Tid := [0, 0]
abbrev t1 : Tid := [5, 5]
abbrev t2 : Tid := [6, 6]

theorem inBox_t0 : InBox d2 t0 := ⟨by decide, by decide, trivial⟩
theorem inBox_t0' : InBox d2 [0, 1] := ⟨by decide, by decide, trivial⟩

/-- 1. Not reflexive: nothing is grouped at all. -/
example : ¬ ThreadSound d2 (fun _ _ _ => False) := fun h => h.1 (k := 0) (p := [0, 0])

/-- 5. Not bottom-separating: everything is grouped, including two distinct threads. -/
example : ¬ ThreadSound d2 (fun _ _ _ => True) := by
  intro h
  have := h.2.2.2.2 (p := t0) (q := [0, 1]) inBox_t0 inBox_t0' trivial
  simp at this

/-- 4. Not monotone: scope `1` groups a pair that the coarser scope `0` does not. -/
example : ¬ ThreadSound d2 (fun k p q => if k = 1 then True else p = q) := by
  intro h
  have := h.2.2.2.1 (k := 1) (k' := 0) (p := t0) (q := t1) (by decide) (by simp)
  simp at this

/-- 2. Not symmetric: one ordered pair is grouped and its reverse is not. -/
example : ¬ ThreadSound d2 (fun _ p q => p = q ∨ (p = t0 ∧ q = t1)) := by
  intro h
  have := h.2.1 (k := 0) (p := t0) (q := t1) (Or.inr ⟨rfl, rfl⟩)
  simp at this

/-- 3. Not transitive: `t0 ~ t1` and `t1 ~ t2`, but `t0` and `t2` are in no common group. -/
example : ¬ ThreadSound d2
    (fun _ p q => p = q ∨ (p = t0 ∧ q = t1) ∨ (p = t1 ∧ q = t0)
                        ∨ (p = t1 ∧ q = t2) ∨ (p = t2 ∧ q = t1)) := by
  intro h
  have := h.2.2.1 (k := 0) (p := t0) (q := t1) (r := t2)
    (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  simp at this

/-! ### End to end: a tiled kernel

Four threads in two blocks of two, `dims = [2,2]` and the barrier at scope `1`. Each thread writes
its own scratch cell, hits the barrier, then reads *its block-mate's* cell and writes its own
output. Read as one fork this is a race — one thread's write is another's read — and `wfB` refuses
it. After `splitScoped` the two phases are separate forks, every fork is independent, and `wfB`
accepts the same work. This is the program `docs/threading/thread-model.md` § 1 says the repository
could not express. -/

section Tiled
open Paralever.Lang Paralever.Lang.ParProg

/-- The other thread of my block: same block, other lane. -/
private def mate (i : Nat) : Nat := 2 * (i / 2) + (1 - i % 2)

/-- A thread of another block — the negative twin. -/
private def stranger (i : Nat) : Nat := (i + 2) % 4

private def tile (partner : Nat → Nat) (i : Nat) : ParProg :=
  block [.store i (.lit (i + 1)), .syncAt 1,
         .load 0 (partner i), .store (10 + i) (.reg 0)]

private def tiled (partner : Nat → Nat) : ParProg :=
  .par ((List.range 4).map (tile partner))

private def split (partner : Nat → Nat) : ParProg := splitScoped [2, 2] 1 (tiled partner)

-- the barrier is in straight-line position, at one scope, with no register crossing it
#guard uniformB 1 (tiled mate)

-- as one fork: my write is my block-mate's read, so it is a race
#guard !wfB (tiled mate)

-- split at scope 1: phase before phase, group beside group, and every fork is independent
#guard wfB (split mate)

-- and the barrier is gone, not merely erased by the interpreters
#guard syncAtFreeB (split mate)

-- two groups of two, each running its two phases in order
#guard (match split mate with | .par gs => gs.length | _ => 0) == 2

/-- The accepted form carries the equivalence, with no hypothesis beyond `wfB`. -/
example (ρ : Regs) (σ : State) :
    ParSeqEq (execPar (split mate) ρ) (execSeq (split mate) ρ) σ :=
  splitScoped_parSeqEq [2, 2] 1 (tiled mate) (by decide) ρ σ

/-! The split does not *preserve* the unsplit program's meaning — it *supplies* one. Both
interpreters erase `syncAt`, so the unsplit reading is thread at a time: thread 0 reads cell 1
before thread 1 has written it, and finds `0`. The split reads it after, and finds `2`. A theorem
saying the split equals the unsplit sequential run would therefore be false exactly when the
barrier matters, which is why there is none. -/

private def heapOf (p : ParProg) : Loc → Val :=
  (runSeq (execSeq p (fun _ => 0)) (fun _ => Val.int 0)).2

#guard heapOf (tiled mate) 10 == Val.int 0
#guard heapOf (split mate) 10 == Val.int 2

-- the negative twin: reading *another* group's scratch is still a race after the split, because
-- the groups are the outer fork's threads and their footprints now overlap
#guard !wfB (split stranger)

end Tiled

/-! ### No `sorryAx`, no `ofReduceBool`

`Classical.choice` arrives through `Box.InBox`, and from the compiler rather than from anything
written here: on `v4.37.0-rc2` a `Prop`-valued function defined by pattern matching depends on it,
where on `v4.36.0` the same definition, in a file with no imports at all, depends only on
`propext`. What this gate is for is the other two — a `sorry` that survived, and a `native_decide`
that moved the answer out of the kernel. -/

/-- info: 'Paralever.threadSound' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms threadSound

end Paralever.Test.Threads
