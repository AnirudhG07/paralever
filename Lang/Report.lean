import Lang.Verdict
import Lang.Core.Heaps
import Lang.Compile.Print
import Lang.Load
import Lang.Core.Exec
import Paralever.Search.Explain
import Paralever.Search.Interleave

/-! # Views of a compiled file, for `#eval`

Addresses print as the buffer cells they are (`Layout.show`), so a verdict or a counterexample reads
in the vocabulary of the program that was written. -/

namespace Paralever.Lang
open Paralever

namespace ParProg

mutual

/-- Steps a full run takes: one per memory action, one per join. Mirrors `Prog.stepBound`, which is
the fuel a schedule search needs. -- ref: `Paralever/Search/RaceSearch.lean` -/
def stepBound : ParProg → Nat
  | .load _ _      => 1
  | .store _ _     => 1
  | .loadAt _ _ _  => 1
  | .storeAt _ _ _ => 1
  | .set _ _       => 0
  | .seq a b       => stepBound a + stepBound b
  | .par ss        => stepBoundAll ss + ss.length
  | .label _ s     => stepBound s
  | .synchronize         => 0
  | .syncAt _             => 0
  | .print _             => 0
  | .ifElse _ t e  => max (stepBound t) (stepBound e)
  -- every point's memory actions, plus one join per forked thread
  | .loop n        => n.threadCount * n.threadOps + n.threadCount

def stepBoundAll : List ParProg → Nat
  | []      => 0
  | s :: ss => stepBound s + stepBoundAll ss

end

/-- Threads at the top level of the program. -/
def threadCount : ParProg → Nat
  | .par ss     => ss.length
  | .label _ s  => threadCount s
  | .seq a b    => max (threadCount a) (threadCount b)
  | .loop n     => n.threadCount
  | _           => 1

end ParProg

/-- A report line's label, padded so every value starts at the same column. -/
def field (name : String) : String :=
  let l := name ++ ":"
  "  " ++ l ++ String.ofList (List.replicate (10 - min 10 l.length) ' ')

/-- The `assert` block, under the verdict, or nothing when the file states no claim. -/
def claimLines (c : Compiled) : String :=
  match c.claim with
  | none    => ""
  | some cl => "\n" ++ field "claim" ++ claimBlock c cl "            "

/-- Steps above which the `rounds` line states a bound instead of measuring one.

**Rounds are the one figure in this report that is not proportional to the text.** `time` walks the
program, so a rolled nest — whose whole point is that the term does not grow with the trip counts —
is exactly the program it cannot walk: `wfB` decides a 10⁹-point gemm in no measurable time and
`time` would take 10⁹ steps over it. `stepBound` is the closed form, and above this ceiling it is
what the line reports. -- ref: `docs/language/loops.md` § What rolling does not make cheap -/
def roundsCeiling : Nat := 10000000

/-- The `rounds` line: the two measured spans, or the bound when the program is over the ceiling. -/
def roundsText (c : Compiled) (ρ : Regs) : String :=
  let b := ParProg.stepBound c.prog
  if roundsCeiling < b then
    "not run — " ++ toString b ++ " steps, over the ceiling of " ++ toString roundsCeiling
  else
    toString (time (ParProg.execPar c.prog ρ) c.layout.state) ++ " parallel, "
      ++ toString (time (ParProg.execSeq c.prog ρ) c.layout.state) ++ " sequential"

/-- Memory, footprint and verdict. -/
def checkReport (name : String) (c : Compiled) : String :=
  let L := c.layout
  let nm := c.locName
  let f := ParProg.footprintOf c.prog
  let stray := L.strayLocs f
  let ρ : Regs := fun _ => 0
  name
    ++ "\n" ++ field "memory" ++ ", ".intercalate (L.bufs.map (fun p =>
          p.name ++ toString p.shape ++ " @" ++ toString p.base
            ++ (if c.dead.contains p.name then " (freed)" else "")))
    ++ "  (" ++ toString L.size ++ " cells)"
    ++ "\n" ++ field "reads"  ++ clipNames nm 10 (nubLocs f.reads)
    ++ "\n" ++ field "writes" ++ clipNames nm 10 (nubLocs f.writes)
    ++ (if stray.isEmpty then ""
        else "\n" ++ field "stray" ++ clipLocs 10 stray ++ " — outside every buffer")
    ++ "\n" ++ field "threads" ++ toString (ParProg.threadCount c.prog)
    ++ "\n" ++ field "rounds"  ++ roundsText c ρ
    ++ "\n" ++ field "verdict" ++ verdictBlock c "            " ++ claimLines c ++ "\n"

/-- Cells of one buffer the default `run` view prints before it says how many it left out.
`--all-cells` lifts the limit, and `-n` prints all of the buffer it names. -/
def runCells : Nat := 32

/-! ## What a `print` writes

A print is erased from `execPar` and `execSeq`, so no interpreter produces its output and this is
the only place one means anything. The walk below runs every statement that is *not* a print or a
`seq`/`ifElse` spine through `runSeq ∘ execSeq` — the interpreter the theorems are about — so the
heap a print sees is the heap the semantics gives rather than a second reading of the program.
`Test/Print.lean` gates that: the heap this walk leaves equals the heap `runTaskSeq` leaves.
-- ref: `docs/language/print.md` § Where the output comes from -/

/-- `xs` in runs of `n`. `Layout.chunk` is private, so a print has its own; the fuel is the list's
own length, which is what makes it structural. -/
private def rows (n : Nat) : Nat → List String → List (List String)
  | _,        [] => []
  | 0,        xs => [xs]
  | fuel + 1, xs => xs.take (max n 1) :: rows n fuel (xs.drop (max n 1))

/-- `nm[1, 2]`, or `nm` when there is no subscript. -/
private def subName (nm : String) (idx : List Nat) : String :=
  if idx.isEmpty then nm else nm ++ "[" ++ ", ".intercalate (idx.map toString) ++ "]"

/-- A buffer's cells on one line: a scalar is its value, a vector a list, a matrix a list of rows.
One line per `print`, unlike `run`'s view of the whole heap, because a print sits in a sequence of
them and a reader is following that sequence. -/
private def bufValues (shape : List Nat) (b : Loc) (σ : State) : String :=
  let n := cells shape
  let keep := min n runCells
  let vals := (List.range keep).map (fun k => showVal (σ (b + k)))
  let more := if n == keep then "" else ", … +" ++ toString (n - keep) ++ " more"
  match shape with
  | []     => showVal (σ b)
  | [_]    => "[" ++ ", ".intercalate vals ++ more ++ "]"
  | _ :: c :: _ =>
      let w := max c 1
      let rows := (rows w vals.length vals).map (fun r => "[" ++ ", ".intercalate r ++ "]")
      "[" ++ ", ".intercalate rows ++ more ++ "]"

/-- One `print` statement's line, at the register file and heap that reach it. A cell and a buffer
print as `name = value`, so output says what it is without a label. -/
def showItems (is : List PrintItem) (ρ : Regs) (σ : State) : String :=
  " ".intercalate (is.map fun
    | .text t         => t
    | .exp e          => toString (e.eval ρ)
    | .cell nm idx l  => subName nm idx ++ " = " ++ showVal (σ l)
    | .at nm a e      =>
        nm ++ "[" ++ toString (e.eval ρ) ++ "] = " ++ showVal (σ (a.addr (e.eval ρ)))
    | .buf nm shape b => nm ++ " = " ++ bufValues shape b σ)

mutual

/-- The lines a program writes, and the register file and heap it leaves. -/
def outOf : ParProg → Regs → State → List String × Regs × State
  | .print is,       ρ, σ => ([showItems is ρ σ], ρ, σ)
  | .seq a b,        ρ, σ =>
      let (o, ρ', σ')    := outOf a ρ σ
      let (o', ρ'', σ'') := outOf b ρ' σ'
      (o ++ o', ρ'', σ'')
  | .ifElse c t e,   ρ, σ => if c.eval ρ != 0 then outOf t ρ σ else outOf e ρ σ
  | .label _ s,      ρ, σ => outOf s ρ σ
  | .par ss,         ρ, σ => let (o, σ') := outAll ss ρ σ; (o, ρ, σ')
  | s,               ρ, σ => let (ρ', σ') := runSeq (ParProg.execSeq s ρ) σ; ([], ρ', σ')

/-- The threads in the order `execSeq` runs them: each from the pre-fork registers, the heap
threaded through them in turn, and the fork leaving the registers it started with. -/
def outAll : List ParProg → Regs → State → List String × State
  | [],      _, σ => ([], σ)
  | s :: ss, ρ, σ =>
      let (o, _, σ')  := outOf s ρ σ
      let (o', σ'')   := outAll ss ρ σ'
      (o ++ o', σ'')

end

/-- The program's output. -/
def outputOf (c : Compiled) : List String := (outOf c.prog (fun _ => 0) c.layout.state).1

/-- The heap the output walk leaves — the gate's left-hand side. -/
def heapAfterOut (c : Compiled) : State := (outOf c.prog (fun _ => 0) c.layout.state).2.2

/-- The output, with a heading, or nothing at all when the program has no `print`. -/
def outReport (c : Compiled) : String :=
  match outputOf c with
  | []  => ""
  | out => "output:\n" ++ "\n".intercalate out ++ "\n\n"

/-- The program's output and nothing around it: what `--quiet` prints. A program with no `print` is
then silent, which is the honest answer — `print` is the only thing a program says on its own.
-- ref: `docs/language/cli.md` § Verbosity -/
def quietReport (c : Compiled) : String :=
  match outputOf c with
  | []  => ""
  | out => "\n".intercalate out ++ "\n"

/-- The heap a run leaves: the canonical order, or one `Task` per thread of every fork. -/
def heapAfter (c : Compiled) (threads : Bool) : State :=
  let ρ : Regs := fun _ => 0
  if threads then (ParProg.runTask c.prog ρ c.layout.state).2
             else (ParProg.runTaskSeq c.prog ρ c.layout.state).2

/-- `-n`'s argument: `C` is a buffer, `C[1, 2]` one cell of it. -/
def splitIdx (sel : String) : Except String (String × Option (List Nat)) :=
  let trim := fun (s : String) => s.trimAscii.toString
  match (trim sel).splitOn "[" with
  | [n]       => .ok (trim n, none)
  | [n, rest] =>
      let rest := trim rest
      if !rest.endsWith "]" then .error s!"-n {sel}: a subscript needs a closing ']'"
      else match ((rest.dropEnd 1).toString.splitOn ",").mapM (fun t => (trim t).toNat?) with
        | some idx => .ok (trim n, some idx)
        | none     => .error s!"-n {sel}: a subscript is a comma-separated list of numbers"
  | _         => .error s!"-n {sel}: one subscript, not two"

/-- A buffer's cells, with the note that says which buffer is no longer live. A freed buffer still
has an address, and a later one is placed on its cells, so the two print the same numbers. -/
def bufferLine (c : Compiled) (σ : State) (budget : Option Nat) (p : Placed) : String :=
  let r := p.renderUpTo σ budget
  if c.dead.contains p.name then
    match r.splitOn "\n" with
    | first :: rest => "\n".intercalate ((first ++ "   (freed)") :: rest)
    | []            => r
  else r

/-- The heap after a run, as the buffers that were declared. `racy` marks the heading when the
program has a race, since then it is one schedule's heap rather than the program's value. -/
def runReport (c : Compiled) (threads : Bool) (allCells : Bool := false) (racy : Bool := false) :
    String :=
  let L := c.layout
  let σ := heapAfter c threads
  outReport c
    ++ "heap"
    ++ (if threads then " (real threads)" else "")
    ++ (if racy then " (one schedule)" else "") ++ ":\n"
    ++ "\n".intercalate (L.bufs.map (bufferLine c σ (if allCells then none else some runCells)))
    ++ "\n"

/-- One buffer of the heap after the run, or one cell of it: what `-n` answers.
-- ref: docs/language/cli.md § What `run` prints -/
def runCell (c : Compiled) (threads : Bool) (sel : String) : Except String String := do
  let (name, idx?) ← splitIdx sel
  let L := c.layout
  let σ := heapAfter c threads
  match L.bufs.find? (fun p => p.name == name) with
  | none   =>
      .error (s!"-n {sel}: no buffer named '{name}' — this program declares "
        ++ ", ".intercalate (L.bufs.map (fun p => p.name)))
  | some p =>
      match idx? with
      | none     => .ok (bufferLine c σ none p)
      | some idx =>
          if !L.inRange name idx then
            .error s!"-n {sel}: outside {name} {p.shape}"
          else
            let l := L.at name idx
            .ok s!"{name}[{", ".intercalate (idx.map toString)}] @{l}  {showVal (σ l)}"

/-- The interleaving that realizes a race, replayed against `step`. -/
def raceReport (c : Compiled) : String :=
  let ρ : Regs := fun _ => 0
  let f := ParProg.footprintOf c.prog
  explainParM c.locName (ParProg.stepBound c.prog)
    (ParProg.execPar c.prog ρ) (ParProg.execSeq c.prog ρ) c.layout.state
    (nubLocs (f.reads ++ f.writes))

/-- The autoparallelized program, as `.prl`, with the plan's numbers.

A `synchronize` is outside the proved route (`AutoPar.rewriteOk`), so a program with one is reported
through `ParProg.autoPar` instead: each phase planned on its own, the barriers kept, and the result
checked by `wfB` rather than proved. -- ref: docs/proving/autopar.md § Synchronization -/
def parReport (c : Compiled) : String :=
  if !ParProg.barrierFree c.prog then
    let p := ParProg.autoPar c.prog
    toPrl { c with prog := p }
      ++ "\n-- phases " ++ toString (ParProg.phases (ParProg.flatten c.prog)).length
      ++ ", greedy route (a barrier is outside the proved one)"
      ++ "\n-- independent " ++ toString (ParProg.wfB p) ++ "\n"
  else
  let p := AutoPar.rewrite c.prog
  let (d, l, s) := AutoPar.quality c.prog
  toPrl { c with prog := p }
    ++ "\n-- units " ++ toString (AutoPar.units c.prog).length
    ++ ", stages " ++ toString (AutoPar.planOf c.prog).length
    ++ ", depth " ++ toString d ++ " (sequential " ++ toString s
    ++ ", lower bound " ++ toString l ++ ")"
    ++ "\n-- committed " ++ toString (AutoPar.rewriteOk c.prog)
    ++ ", optimal " ++ toString (AutoPar.optimalB c.prog) ++ "\n"

/-- `autopar --regions`: parallelize only inside the `{ … } :: "name"` regions the file marks.
Every statement outside one is left exactly as written — see docs/proving/autopar.md § Regions. -/
def parRegionReport (c : Compiled) : String :=
  let rs := ParProg.regionNames c.prog
  let p := ParProg.autoParRegions c.prog
  toPrl { c with prog := p }
    ++ "\n-- regions " ++ toString rs.length
    ++ (if rs.isEmpty then "" else ": " ++ String.intercalate ", " rs)
    ++ "\n-- independent " ++ toString (ParProg.wfB p) ++ "\n"

/-! ## Many runs, randomly interleaved

`runReport` shows the canonical order. These show what the children do when the order is not fixed:
each run walks `step` picking a successor at random (`Search/Interleave.lean`), and the runs are
grouped by the outcome they left. A well-formed program has one group however many runs are asked
for — that is `par_seq_eq` being watched rather than read. A racy one has several, or reaches
`wrong`. -- ref: `docs/proving/interleave.md` -/

/-- Every cell of every declared buffer: what two outcomes are compared on, together with the
registers the file names. -/
def arenaCells (L : Layout) : List Loc :=
  (List.range (L.top - L.bot)).map (· + L.bot)

/-- One run under one seed. `probe` and `regs` are what distinguish two outcomes; `heap` is kept so
the group can be printed in the buffers' own vocabulary. -/
structure Interleaved where
  seed  : Nat
  heap  : State
  probe : List Val
  regs  : List Int
  /-- The run reached `wrong`: some schedule detected a race. -/
  wrong : Bool
  /-- The fuel ran out, so this is not an outcome at all. -/
  stalled : Bool

/-- Run the program once under the schedule `seed` names. -/
def interleavedRun (c : Compiled) (fuel : Nat) (probes : List Loc) (seed : Nat) : Interleaved :=
  let ρ₀ : Regs := fun _ => 0
  let (_, conf, halt) :=
    runInterleaved fuel seed (ParProg.execPar c.prog ρ₀) c.layout.state
  let stalled := halt == .outOfFuel
  match conf with
  | .wrong      =>
      { seed, heap := c.layout.state, probe := [], regs := [], wrong := true, stalled := false }
  | .run p σ    =>
      let ρ := match p with | .pure ρ => ρ | _ => ρ₀
      { seed, heap := σ, probe := probes.map σ, regs := c.regs.map (fun r => ρ r.2)
      , wrong := false, stalled }

/-- Two runs left the same thing behind. -/
def Interleaved.sameAs (a b : Interleaved) : Bool :=
  a.wrong == b.wrong && a.stalled == b.stalled && a.probe == b.probe && a.regs == b.regs

/-- Group runs by outcome, keeping the order in which the outcomes first appeared, so the canonical
one (seed 0 runs first) is listed first when it occurs. -/
private def groupGo : Nat → List Interleaved → List (Interleaved × List Nat)
  | _,        []      => []
  | 0,        r :: _  => [(r, [r.seed])]
  | fuel + 1, r :: rs =>
      let same := rs.filter (Interleaved.sameAs r)
      let rest := rs.filter (fun x => !Interleaved.sameAs r x)
      (r, r.seed :: same.map (·.seed)) :: groupGo fuel rest

def groupOutcomes (rs : List Interleaved) : List (Interleaved × List Nat) := groupGo rs.length rs

/-- Fuel for one interleaved run. A run under an arbitrary schedule takes `stepBound` steps when the
program's control flow does not depend on a raced cell, and may take more when it does, so the bound
is doubled and padded rather than used as written. -/
def interleaveFuel (c : Compiled) : Nat := 2 * ParProg.stepBound c.prog + 1024

/-- `n` runs of the program, under the schedules that seeds `0` to `n-1` name. -/
def interleavedRuns (c : Compiled) (n : Nat) : List Interleaved :=
  (List.range n).map (interleavedRun c (interleaveFuel c) (arenaCells c.layout))

/-- How many outcomes `n` random schedules found. One is the theorem holding; more than one means
the program has a race. -/
def distinctOutcomes (c : Compiled) (n : Nat) : Nat := (groupOutcomes (interleavedRuns c n)).length

/-- `--run-again N`: N runs under random schedules, grouped by outcome.

The heading is the whole answer: *N runs, 1 outcome* is the theorem holding in front of the reader,
and more than one outcome means the program has a race and the schedule decides what it computes.
-- ref: `docs/proving/interleave.md` § What the report says -/
def interleaveReport (c : Compiled) (n : Nat) (allCells : Bool := false)
    (only : Option String := none) : String :=
  let runs := interleavedRuns c (max n 1)
  let groups := groupOutcomes runs
  let budget := if allCells then none else some runCells
  -- outcomes are told apart on the whole arena; `--buffer` narrows only what is printed
  let shown := match only with
    | none    => c.layout.bufs
    | some nm => c.layout.bufs.filter (fun p => p.name == nm)
  let plural := fun (k : Nat) (one many : String) => if k == 1 then one else many
  let head :=
    toString runs.length ++ " " ++ plural runs.length "run" "runs"
      ++ plural runs.length " under a random schedule, " " under random schedules, "
      ++ toString groups.length ++ " distinct "
      ++ plural groups.length "outcome" "outcomes"
      ++ (if groups.length > 1 then " — the schedule decides what this program computes.\n"
          else if runs.length == 1 then ".\n"
          else " — every schedule agreed.\n")
  let seedList := fun (ss : List Nat) =>
    if ss.length ≤ 8 then " ".intercalate (ss.map toString)
    else " ".intercalate ((ss.take 8).map toString) ++ " … +" ++ toString (ss.length - 8)
  let body := groups.zipIdx.map fun (g, i) =>
    let (r, seeds) := g
    let label :=
      (if groups.length == 1 then "outcome"
       else "outcome " ++ toString (i + 1))
        ++ " — " ++ toString seeds.length ++ " " ++ plural seeds.length "run" "runs"
        ++ " (seed" ++ (if seeds.length == 1 then " " else "s ") ++ seedList seeds ++ ")"
    if r.wrong then label ++ ": wrong — this schedule caught a race"
    else if r.stalled then label ++ ": still running when the step budget ran out"
    else label ++ "\n"
      ++ "\n".intercalate (shown.map (bufferLine c r.heap budget))
  head ++ "\n" ++ "\n\n".intercalate body ++ "\n"

end Paralever.Lang
