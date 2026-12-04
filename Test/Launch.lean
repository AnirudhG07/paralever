import Lang.Core.Launch

/-! # A kernel that does not know its grid

The shape is written at the call site, so the same kernel body runs at `[2, 2]`, `[1, 4]` and
`[2, 4]` with no edit. What the kernel may read of the launch is what CUDA gives it: its own
coordinate, and the block width — `blockDim`, passed in rather than baked in.

Rationale: `docs/threading/loop-barriers.md`. -/

namespace Paralever.Test.Launch

open Paralever Paralever.Lang Paralever.Lang.ParProg

/-- Thread `t` of block `b` publishes a value, waits for its block, then reads the value published
by its mirror image within the block. Nothing here names a grid size: `ns` is the launch shape and
`p` the coordinate, both supplied from outside. -/
private def mirror (ns : List Nat) (p : List Nat) : ParProg :=
  let w := ns.getD 1 1                       -- blockDim
  let b := p.getD 0 0
  let t := p.getD 1 0
  let g := b * w + t                         -- the global thread id
  block
    [ .store (100 + g) (.lit (Int.ofNat g + 1))
    , syncBlock
    , .load 0 (100 + b * w + (w - 1 - t))
    , .store (200 + g) (.reg 0) ]

private def run (ns : List Nat) : ParProg := launchScoped ns 1 (mirror ns)

/-! ### The same body at three shapes -/

#guard launchOK [2, 2] 1 (mirror [2, 2])
#guard launchOK [1, 4] 1 (mirror [1, 4])
#guard launchOK [2, 4] 1 (mirror [2, 4])

-- as one fork it is a race at every shape, which is what the barrier is there for
#guard !wfB (launchBox [2, 2] (mirror [2, 2]))
#guard !wfB (launchBox [2, 4] (mirror [2, 4]))

-- the number of groups is the number of blocks, so `[1, 4]` is one block and `[2, 4]` is two
#guard (match run [1, 4] with | .par gs => gs.length | _ => 0) == 1
#guard (match run [2, 4] with | .par gs => gs.length | _ => 0) == 2

/-- The equivalence, for a launch written this way. -/
example (ρ : Regs) (σ : State) :
    ParSeqEq (execPar (run [2, 4]) ρ) (execSeq (run [2, 4]) ρ) σ :=
  launchScoped_parSeqEq [2, 4] 1 (mirror [2, 4]) (by decide) ρ σ

/-! ### And it computes the mirror, at each shape -/

private def heapOf (p : ParProg) : Loc → Val :=
  (runSeq (execSeq p (fun _ => 0)) (fun _ => Val.int 0)).2

private def mirrorOK (ns : List Nat) : Bool :=
  let w := ns.getD 1 1
  (List.range (Box.prodN ns)).all (fun g =>
    let b := g / w; let t := g % w
    heapOf (run ns) (200 + g) == Val.int (Int.ofNat (b * w + (w - 1 - t)) + 1))

#guard mirrorOK [2, 2]
#guard mirrorOK [1, 4]
#guard mirrorOK [2, 4]

/-! ### `coordOf` is `linBox`'s inverse, which is what makes the row-major launch order the one
`shares_iff_chunk` assumes. -/

#guard (List.range 8).all (fun i => Box.linBox [2, 4] (coordOf [2, 4] i) == i)
#guard coordOf [2, 4] 5 == [1, 1]

end Paralever.Test.Launch
