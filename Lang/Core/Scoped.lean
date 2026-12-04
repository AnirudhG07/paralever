import Lang.Core.Analysis
import Paralever.Threads.Boxed

/-! # Scoped barriers, compiled to nested forks

`syncAt k` stops the threads sharing a scope-`k` group and leaves the other groups running. Neither
interpreter gives it a meaning — both erase it, as they erase `synchronize` — because `ParM` has no
synchronisation node. Its meaning is this file: `splitScoped` turns one fork carrying a barrier
into a fork over *groups*, each running its phases in order, each phase a fork over the group's
threads. The result contains no barrier, so the proved route applies to it unchanged.

Nothing in `Core/` or `Theory/` changes, and `par_seq_eq` gains no hypothesis.
Rationale: `docs/threading/thread-model.md` § 5. -/

namespace Paralever.Lang

open Paralever Paralever.Box

namespace ParProg

/-- Whether a statement is a scoped barrier. -/
def isSyncAt : ParProg → Bool
  | .syncAt _ => true
  | _         => false

/-- The scope a statement cuts at, if it cuts. -/
def syncScope : ParProg → Option Nat
  | .syncAt k => some k
  | _         => none

/-! ### Phases of one thread -/

def syncPhasesGo : List ParProg → List ParProg × List (List ParProg)
  | []      => ([], [])
  | s :: ss =>
      if s.isSyncAt then ([], (syncPhasesGo ss).1 :: (syncPhasesGo ss).2)
      else (s :: (syncPhasesGo ss).1, (syncPhasesGo ss).2)

/-- A thread body's phases, in order, split at every `syncAt`. Always at least one, so a thread
with no barrier is one phase and `splitScoped` leaves it where it was. -/
def syncPhases (s : ParProg) : List (List ParProg) :=
  (syncPhasesGo (flatten s)).1 :: (syncPhasesGo (flatten s)).2

/-- Every scope cut in a thread body, in order. -/
def syncScopes (s : ParProg) : List Nat := (flatten s).filterMap syncScope

/-! ### The split

A scope-`k` group is a run of `groupSize ns k` consecutive threads, because `boxed`'s groups are
coordinate prefixes and `linBox` is row-major — `Threads/Boxed.lean`'s `shares_iff_chunk`. So the
grouping is a slice of the thread list, with no search and no per-pair test. -/

/-- `xs` cut into runs of `g`, in order. Indexed rather than recursive, so `g = 0` needs no case
and nothing needs a termination argument. -/
def chunksOf {α : Type} (g : Nat) (xs : List α) : List (List α) :=
  (List.range ((xs.length + g - 1) / g)).map (fun i => (xs.drop (i * g)).take g)

/-- Thread-major phases regrouped phase-major: `phaseAt j ts` is every thread's `j`th phase. -/
def phaseAt (j : Nat) (ts : List (List (List ParProg))) : List ParProg :=
  ts.map (fun t => block (t.getD j []))

/-- **The barrier, compiled.** One fork over the groups; inside a group, the phases in order; each
phase a fork over that group's threads. `syncAt 0` has one group and degenerates to the whole-fork
join-and-refork; a finer scope keeps the groups running alongside each other, which is what makes
`__syncthreads()` different from a join. -/
def splitScopedPar (ns : List Nat) (k : Scope) (ss : List ParProg) : ParProg :=
  let ts := ss.map syncPhases
  let nph := (ts.headD []).length
  .par ((chunksOf (groupSize ns k) ts).map
    (fun grp => block ((List.range nph).map (fun j => ParProg.par (phaseAt j grp)))))

/-- `splitScopedPar` at every fork of the program. -/
def splitScoped (ns : List Nat) (k : Scope) : ParProg → ParProg
  | .par ss    => splitScopedPar ns k ss
  | .seq a b   => .seq (splitScoped ns k a) (splitScoped ns k b)
  | .label n s => .label n (splitScoped ns k s)
  | s          => s

/-! ### When the split is legal

Two side conditions, and the second is the one `AutoPar/Rewrite.lean:34-39` records as missing.

1. **Uniformity.** A barrier must sit in straight-line position — not under an `ifElse`, a `loop`
   or a nested fork — and every thread of a fork must cut at the same scope the same number of
   times. Because a kernel here is a Lean function of the index, a barrier written in straight-line
   position is at the same point in every thread by construction, so barrier *divergence* is
   structurally impossible and only control flow can break uniformity.
   -- ref: Betts et al., *GPUVerify*, OOPSLA 2012 — the synchronous delayed-visibility semantics
2. **Register liveness.** A fork restores the pre-fork register file, so a register written before
   the barrier and read after it would go stale. `cutOK` is that condition, applied at each cut. -/

/-- No barrier anywhere below this statement — inside an `ifElse`, a `loop` or a nested fork. -/
def syncAtFreeB : ParProg → Bool
  | .syncAt _     => false
  | .seq a b      => syncAtFreeB a && syncAtFreeB b
  | .par ss       => ss.all syncAtFreeB
  | .label _ s    => syncAtFreeB s
  | .ifElse _ t e => syncAtFreeB t && syncAtFreeB e
  | _             => true

/-- A thread body cuts legally: every statement of its chain is either the barrier itself or
contains none, and every cut it makes is at scope `k`. -/
def threadUniformB (k : Scope) (s : ParProg) : Bool :=
  (flatten s).all (fun u => u.isSyncAt || syncAtFreeB u) && (syncScopes s).all (· == k)

/-- Every cut in a thread body is register-closed, so no register crosses the barrier. -/
def threadCutOKB (s : ParProg) : Bool :=
  let phs := syncPhases s
  (List.range (phs.length - 1)).all (fun i =>
    cutOK ((phs.take (i + 1)).flatten) ((phs.drop (i + 1)).flatten))

/-- **The gate on `splitScoped`.** Every thread cuts at `k`, in straight-line position, the same
number of times, and no register crosses a cut. -/
def uniformB (k : Scope) : ParProg → Bool
  | .par ss    => ss.all (fun s => threadUniformB k s && threadCutOKB s)
                    && ss.all (fun s => (syncPhases s).length == (syncPhases (ss.headD .synchronize)).length)
  | .seq a b   => uniformB k a && uniformB k b
  | .label _ s => uniformB k s
  | s          => syncAtFreeB s

/-! ### The split removes the barrier

Both interpreters erase `syncAt`, so a barrier that *survived* the split would not be an error — it
would silently mean the barrier-free program. That is the one thing worth proving here, and it is
what makes `splitScoped` a compilation step rather than a hint. -/

/-- A chain is barrier-free when each of its statements is. -/
theorem syncAtFreeB_block : ∀ us : List ParProg,
    syncAtFreeB (block us) = us.all syncAtFreeB := by
  intro us
  induction us with
  | nil => simp [block, syncAtFreeB]
  | cons u us ih => cases us with
    | nil => simp [block]
    | cons v vs => simp [block, syncAtFreeB, ih]

/-- A statement of a phase is a statement of the thread, and never the barrier itself: the cut is
dropped rather than kept. -/
theorem mem_syncPhasesGo : ∀ (us : List ParProg) (ph : List ParProg) (u : ParProg),
    (ph = (syncPhasesGo us).1 ∨ ph ∈ (syncPhasesGo us).2) → u ∈ ph →
    u ∈ us ∧ u.isSyncAt = false := by
  intro us
  induction us with
  | nil =>
      intro ph u hph hu
      rcases hph with h | h
      · subst h; simp [syncPhasesGo] at hu
      · simp [syncPhasesGo] at h
  | cons s ss ih =>
      intro ph u hph hu
      by_cases hs : s.isSyncAt = true
      · -- the cut starts a fresh phase, so every phase here is one of the tail's
        simp only [syncPhasesGo, hs, ite_true] at hph
        rcases hph with h | h
        · simp [h] at hu
        · rcases List.mem_cons.1 h with h | h
          · exact ⟨List.mem_cons_of_mem _ (ih ph u (Or.inl h) hu).1, (ih ph u (Or.inl h) hu).2⟩
          · exact ⟨List.mem_cons_of_mem _ (ih ph u (Or.inr h) hu).1, (ih ph u (Or.inr h) hu).2⟩
      · simp only [Bool.not_eq_true] at hs
        simp only [syncPhasesGo, hs, Bool.false_eq_true, ite_false] at hph
        rcases hph with h | h
        · subst h
          rcases List.mem_cons.1 hu with h | h
          · exact ⟨h ▸ List.mem_cons_self, h ▸ hs⟩
          · exact ⟨List.mem_cons_of_mem _ (ih _ u (Or.inl rfl) h).1, (ih _ u (Or.inl rfl) h).2⟩
        · exact ⟨List.mem_cons_of_mem _ (ih ph u (Or.inr h) hu).1, (ih ph u (Or.inr h) hu).2⟩

/-- A statement of a phase is barrier-free: `threadUniformB` leaves it only two ways to be, and
`mem_syncPhasesGo` has ruled out the other one. -/
theorem phase_syncAtFree {k : Scope} {s : ParProg} {ph : List ParProg} {u : ParProg}
    (h : threadUniformB k s = true) (hph : ph ∈ syncPhases s) (hu : u ∈ ph) :
    syncAtFreeB u = true := by
  have hmem := mem_syncPhasesGo (flatten s) ph u (by simpa [syncPhases] using List.mem_cons.1 hph) hu
  rw [threadUniformB, Bool.and_eq_true] at h
  have := (List.all_eq_true.1 h.1) u hmem.1
  simpa [hmem.2] using this

/-- An element of a list's `j`th entry is an element of one of its entries. -/
theorem getD_nil_mem {α : Type} (l : List (List α)) (j : Nat) {x : α} (hx : x ∈ l.getD j []) :
    ∃ p ∈ l, x ∈ p := by
  rcases h : l[j]? with _ | p
  · simp [List.getD, h] at hx
  · exact ⟨p, List.mem_of_getElem? h, by simpa [List.getD, h] using hx⟩

/-- A chunk's elements come from the list it chunks. -/
theorem mem_of_mem_chunksOf {α : Type} {g : Nat} {xs : List α} {c : List α} {x : α}
    (hc : c ∈ chunksOf g xs) (hx : x ∈ c) : x ∈ xs := by
  simp only [chunksOf, List.mem_map] at hc
  obtain ⟨i, _, rfl⟩ := hc
  exact List.mem_of_mem_drop (List.mem_of_mem_take hx)

/-- **The compiled fork carries no barrier.** Every statement of every phase came from the thread's
own chain, where `threadUniformB` says it is either the cut — dropped — or barrier-free. Both
interpreters erase a `syncAt`, so this is what distinguishes compiling the barrier from ignoring
it. -/
theorem splitScopedPar_syncAtFree (ns : List Nat) (k : Scope) (ss : List ParProg)
    (h : ∀ s ∈ ss, threadUniformB k s = true) :
    syncAtFreeB (splitScopedPar ns k ss) = true := by
  simp only [splitScopedPar, syncAtFreeB, List.all_eq_true, List.mem_map]
  rintro _ ⟨grp, hgrp, rfl⟩
  rw [syncAtFreeB_block]
  simp only [List.all_eq_true, List.mem_map]
  rintro _ ⟨j, _, rfl⟩
  simp only [syncAtFreeB, phaseAt, List.all_eq_true, List.mem_map]
  rintro _ ⟨t, ht, rfl⟩
  rw [syncAtFreeB_block]
  -- `t` is some thread's phase list, and the `j`th entry is either one of its phases or empty
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (mem_of_mem_chunksOf hgrp ht)
  exact List.all_eq_true.2 fun u hu =>
    let ⟨_, hph, hu'⟩ := getD_nil_mem _ j hu
    phase_syncAtFree (h s hs) hph hu'

/-- **Par = Seq for the compiled kernel.** No new hypothesis: `splitScoped` produces an ordinary
program and `par_seq_eq` applies to it unchanged. What the split buys is that `wfB` can accept it —
one fork carrying a barrier is checked across the barrier and refused. -/
theorem splitScoped_parSeqEq (ns : List Nat) (k : Scope) (s : ParProg)
    (hw : wfB (splitScoped ns k s) = true) (ρ : Regs) (σ : State) :
    ParSeqEq (execPar (splitScoped ns k s) ρ) (execSeq (splitScoped ns k s) ρ) σ :=
  par_seq_eq hw ρ σ

end ParProg

end Paralever.Lang
