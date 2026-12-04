import Lang.Compile.Lower
import Lang.Core.Analysis
import Paralever.AutoPar.Print

/-! # Printing a compiled file back out

`toPrl` writes `.prl` text, addresses as the buffer names they fall in, and `roundTrips` is the gate
on the reader. `toLean` writes the `paralever { … }` block through `AutoPar.surface`, so the Lean
form has one printer. `highlight` is the same text with ANSI colour, in the editor grammar's token
classes. Loops and names are gone by now: what prints is the unrolled program `wfB` decides on. -/

namespace Paralever.Lang
open Paralever Paralever.Lang

-- Structural equality on programs, for the round-trip gate below. Not in the language's own
-- module: the theory never compares two programs, only runs them.
deriving instance BEq for Paralever.Lang.PrintItem
deriving instance BEq for Paralever.Lang.ParProg

/-! ## `.prl` out -/

private def ind (d : Nat) : String := String.ofList (List.replicate (2 * d) ' ')

/-- An address as the cell it names: `A[1, 2]` when exactly one buffer owns it, `[13]` otherwise.
A location with two owners is a range that was freed and placed again, and the name that was live
there is not recoverable from the program — the raw address is. -/
def addrStr (L : Layout) (l : Loc) : String :=
  let owners := L.bufs.filter (fun p => p.base ≤ l && l < p.base + p.toBuf.size)
  if owners.length == 1 then (L.nameOf l).getD ("[" ++ toString l ++ "]")
  else "[" ++ toString l ++ "]"

/-- The buffer holding this range, for a computed access: the name alone when the range is the
whole buffer, and `A[lo..hi]` when it is a slice of one — which is the form that reads back.
-- ref: `docs/language/prl.md` § Slices -/
private def refName (L : Layout) (a : ArrRef) : Option String :=
  (L.bufs.find? (fun p => p.base ≤ a.base && a.base + a.len ≤ p.base + p.toBuf.size)).map
    fun p =>
      if p.base == a.base && a.len == p.toBuf.size then p.name
      else
        let lo := a.base - p.base
        p.name ++ "[" ++ toString lo ++ ".." ++ toString (lo + a.len) ++ "]"

/-- Whether an expression answers in `0`/`1`, so that a `min` of two of them is an `&&` rather than
a numeric minimum. Syntactic, and only ever used to choose a spelling. -/
def isCond : AExp → Bool
  | .lt _ _  => true
  | .eq _ _  => true
  | .not _   => true
  | .min a b => isCond a && isCond b
  | .max a b => isCond a && isCond b
  | _        => false

/-- An expression, in the `.prl` grammar. The derived conditions are printed as what they were
written as — `!(a < b)` as `a >= b`, a `min` of two conditions as `&&` — so a program read back is
the program as typed. -- ref: `docs/language/prl.md` § Conditions -/
def expStr : AExp → String
  | .not (.lt a b) => "(" ++ expStr a ++ " >= " ++ expStr b ++ ")"
  | .not (.eq a b) => "(" ++ expStr a ++ " != " ++ expStr b ++ ")"
  | .min a b => if isCond a && isCond b
                then "(" ++ expStr a ++ " && " ++ expStr b ++ ")"
                else "min(" ++ expStr a ++ ", " ++ expStr b ++ ")"
  | .max a b => if isCond a && isCond b
                then "(" ++ expStr a ++ " || " ++ expStr b ++ ")"
                else "max(" ++ expStr a ++ ", " ++ expStr b ++ ")"
  | .lit n   => toString n
  | .reg r   => "%" ++ toString r
  | .add a b => "(" ++ expStr a ++ " + " ++ expStr b ++ ")"
  | .sub a b => "(" ++ expStr a ++ " - " ++ expStr b ++ ")"
  | .mul a b => "(" ++ expStr a ++ " * " ++ expStr b ++ ")"
  | .div a b => "(" ++ expStr a ++ " / " ++ expStr b ++ ")"
  -- `a <= b` is `b >= a` and `a > b` is `b < a`: the relation survives, the side it is written
  -- from is whichever has no constructor of its own.
  | .lt a b  => "(" ++ expStr a ++ " < " ++ expStr b ++ ")"
  | .eq a b  => "(" ++ expStr a ++ " == " ++ expStr b ++ ")"
  | .not a   => "!(" ++ expStr a ++ ")"

/-- One `print` item, in `.prl` spelling. The name travels inside the item, so this needs no
`Layout`: a print is erased from the program, and an erased statement cannot be re-resolved. -/
def itemStr : PrintItem → String
  | .text t        => "\"" ++ t ++ "\""
  | .exp e         => expStr e
  | .buf nm _ _    => nm
  | .at nm _ e     => nm ++ "[" ++ expStr e ++ "]"
  | .cell nm idx _ =>
      if idx.isEmpty then nm
      else nm ++ "[" ++ ", ".intercalate (idx.map toString) ++ "]"

mutual

/-- The lines of one statement, indented to depth `d`. -/
partial def stmtLines (L : Layout) (d : Nat) : ParProg → List String
  | .load r l      => [ind d ++ "%" ++ toString r ++ " := " ++ addrStr L l]
  | .store l e     => [ind d ++ addrStr L l ++ " := " ++ expStr e]
  | .set r e       => [ind d ++ "%" ++ toString r ++ " := " ++ expStr e]
  | .seq a b       => stmtLines L d a ++ stmtLines L d b
  | .par ss        => parLines L d ss none
  | .label nm s    =>
      match s with
      | .par ss => parLines L d ss (some nm)
      | _       => (ind d ++ "{") :: stmtLines L (d + 1) s ++ [ind d ++ "} :: \"" ++ nm ++ "\""]
  | .loadAt r a e  =>
      [ind d ++ "%" ++ toString r ++ " := "
        ++ (refName L a).getD ("[" ++ toString a.base ++ "]") ++ "[" ++ expStr e ++ "]"]
  | .storeAt a e v =>
      [ind d ++ (refName L a).getD ("[" ++ toString a.base ++ "]")
        ++ "[" ++ expStr e ++ "] := " ++ expStr v]
  | .ifElse c t e  =>
      let eb := stmtLines L (d + 1) e
      (ind d ++ "if " ++ expStr c ++ " {") :: stmtLines L (d + 1) t
        ++ (if eb.isEmpty then [ind d ++ "}"] else (ind d ++ "} else {") :: eb ++ [ind d ++ "}"])
  | .synchronize         => [ind d ++ "synchronize"]
  -- no surface keyword yet, so this is the Lean form's vocabulary, as `loop` is below
  | .syncAt k            => [ind d ++ "syncAt " ++ toString k]
  | .print is            => [ind d ++ "print " ++ ", ".intercalate (is.map itemStr)]
  -- a rolled nest has no `.prl` form yet, so it is written in the Lean form's vocabulary
  -- -- ref: `docs/language/loops.md`
  | .loop nst            =>
      (ind d ++ "parfor "
        ++ ", ".intercalate (ParProg.showLevels nst.ivs nst.sizes nst.lo nst.step)
        ++ " fork " ++ toString nst.parDepth ++ " {")
        :: nst.body.map (fun st => ind (d + 1) ++ ParProg.showNestStmt st)
        ++ [ind d ++ "}"]

/-- `parallel {…} | {…}`, one thread per group, with an optional `:: "name"`. -/
partial def parLines (L : Layout) (d : Nat) (ss : List ParProg) (nm : Option String) :
    List String :=
  let bodies := ss.map (stmtLines L (d + 1))
  let tail := nm.elim "" (fun n => " :: \"" ++ n ++ "\"")
  match bodies with
  | []      => [ind d ++ "parallel {" ++ tail, ind d ++ "}"]
  | b :: bs =>
      (ind d ++ "parallel {") :: b
        ++ (bs.flatMap (fun c => (ind d ++ "} | {") :: c))
        ++ [ind d ++ "}" ++ tail]

end

/-- A buffer's declaration; `at` appears only when the base is not the allocator's. -/
def declStr (p : Placed) (expected : Loc) : String :=
  let shape := if p.shape.isEmpty then "" else "[" ++ ", ".intercalate (p.shape.map toString) ++ "]"
  let atPart := if p.base == expected then "" else " at " ++ toString p.base
  let init := if p.init.isEmpty then "" else " = " ++ ", ".intercalate (p.init.map toString)
  "buf " ++ p.name ++ shape ++ atPart ++ init

/-- Buffers a later declaration overlaps: these must have been freed before it. -/
def reused (L : Layout) : List String := go L.bufs []
where
  go : List Placed → List Placed → List String
    | [],      _    => []
    | p :: ps, live =>
        let hit := live.filter (fun q =>
          !(decide (q.base + q.toBuf.size ≤ p.base) || decide (p.base + p.toBuf.size ≤ q.base)))
        hit.map (fun q => q.name)
          ++ go ps ((live.filter (fun q => !(hit.map (fun r => r.name)).contains q.name)) ++ [p])

/-- Every declaration, in placement order, with a `free` wherever a later buffer reclaims an
earlier one's space — which is what a base below the allocator's cursor means. -/
def declLines (L : Layout) : List String := go L.bufs 0 []
where
  go : List Placed → Loc → List Placed → List String
    | [],      _,    _    => []
    | p :: ps, next, live =>
        let hit := live.filter (fun q =>
          !(decide (q.base + q.toBuf.size ≤ p.base) || decide (p.base + p.toBuf.size ≤ q.base)))
        hit.map (fun q => "free " ++ q.name)
          ++ declStr p next
          :: go ps (max next (p.base + p.toBuf.size))
               ((live.filter (fun q => !(hit.map (fun r => r.name)).contains q.name)) ++ [p])

/-- **A compiled file as `.prl` text.** A `free` that returned space is printed where the space is
claimed again; one that only ended a name's scope is printed after the program, where it has the
same effect and cannot shadow the statements that still use the name. -/
def toPrl (c : Compiled) : String :=
  let ds := declLines c.layout
  let late := (c.dead.filter (fun n => !(reused c.layout).contains n)).map (fun n => "free " ++ n)
  "\n".intercalate (ds ++ (if ds.isEmpty then [] else [""]) ++ stmtLines c.layout 0 c.prog
                       ++ (if late.isEmpty then [] else "" :: late)) ++ "\n"

mutual

/-- Right-nest every `;`-chain, descending into forks and branches. `seq` is associative under
`execPar` (`bind` associativity), so this is the normal form the round trip is stated modulo —
`whileAtMost` nests its unrolling the other way. -/
partial def norm (p : ParProg) : ParProg := ParProg.block ((ParProg.flatten p).map normStmt)

partial def normStmt : ParProg → ParProg
  | .par ss       => .par (ss.map norm)
  | .label n s    => .label n (norm s)
  | .ifElse c t e => .ifElse c (norm t) (norm e)
  | s             => s

end

/-- **The round trip**: the printed form reads back as the same program, up to `;`-associativity,
and the same memory. -/
def roundTrips (src : String) : Bool :=
  match ofString src with
  | .error _ => false
  | .ok c    =>
      match ofString (toPrl c) with
      | .error _ => false
      | .ok c'   => norm c'.prog == norm c.prog && c'.dead == c.dead
                      && c'.layout.bufs.map (fun p => p.base) == c.layout.bufs.map (fun p => p.base)
                      && c'.layout.data == c.layout.data

/-! ## Lean out -/

/-- Initial contents as an `Init` term. A bare list is `List Nat` where `Init` is expected, so the
coercion does not fire and the printer names `data` itself. -/
private def initStr (xs : List Int) : String :=
  " (data [" ++ ", ".intercalate (xs.map fun k =>
    if k < 0 then "(" ++ toString k ++ ")" else toString k) ++ "])"

/-- The file as Lean: the `Layout` and the `paralever { … }` block, ready to paste.

Two forms of layout, and which one is printed is decided, not chosen. `Layout.of` places buffers
consecutively from 0, so it reproduces the addresses the program was compiled against only when the
file placed nothing by hand and freed nothing; otherwise the explicit bases are printed, which
`docs/language/layout.md` allows for exactly this reason. A `.prl` program's addresses are already resolved,
so a layout that moved them would be a different program. -/
def toLean (c : Compiled) : String :=
  let bufs := c.layout.bufs
  let decl := fun (p : Placed) =>
    "buf \"" ++ p.name ++ "\" " ++ toString p.shape
      ++ (if p.init.isEmpty then "" else initStr p.init)
  let placed := fun (p : Placed) =>
    "{ name := \"" ++ p.name ++ "\", shape := " ++ toString p.shape
      ++ ", init := [" ++ ", ".intercalate (p.init.map toString) ++ "]"
      ++ ", base := " ++ toString p.base ++ " }"
  let layout :=
    if (alloc 0 (bufs.map Placed.toBuf)).map Placed.base == bufs.map Placed.base then
      "def L : Layout := Layout.of\n  [ " ++ "\n  , ".intercalate (bufs.map decl) ++ " ]"
    else
      "-- placed by hand or on freed cells, so the addresses are printed rather than re-allocated"
        ++ (if c.dead.isEmpty then "" else
             "\n-- freed, in declaration order: " ++ ", ".intercalate c.dead)
        ++ "\ndef L : Layout := { bufs :=\n  [ "
        ++ "\n  , ".intercalate (bufs.map placed) ++ " ] }"
  layout ++ "\n\ndef prog : ParProg := "
    ++ AutoPar.surface c.prog (fun a => (refName c.layout a).elim (AutoPar.refPair a)
         (fun nm => "(L.ref \"" ++ nm ++ "\")")) ++ "\n"

/-! ## Colour

A scan over the text, not the AST, so a file that does not compile still prints. -/

private def esc : String := String.ofList [Char.ofNat 27]
private def col (n : String) (s : String) : String := esc ++ "[" ++ n ++ "m" ++ s ++ esc ++ "[0m"

/-- ANSI colour for one token class. -/
def paint : String → String → String
  | "comment",  s => col "2"  s
  | "keyword",  s => col "35" s
  | "register", s => col "36" s
  | "number",   s => col "33" s
  | "string",   s => col "32" s
  | "assign",   s => col "1"  s
  | _,          s => s

/-- The token scan: every token paired with its class, the empty string for text that carries none.
Concatenating the second components returns the input exactly, which `#guard` below checks.

A scan over the text rather than the AST, so a file that does not compile still prints and a
fragment colours as well as a whole file. Both renderers below are folds over this one list, so
ANSI and HTML can never disagree about where a token begins. -- ref: `docs/language/prl.md` § Colour -/
partial def prlTokens (src : String) : List (String × String) := go src.toList
where
  go : List Char → List (String × String)
    | [] => []
    | '-' :: '-' :: rest =>
        let (line, tail) := (rest.takeWhile (· != '\n'), rest.dropWhile (· != '\n'))
        ("comment", "--" ++ String.ofList line) :: go tail
    | ':' :: '=' :: rest => ("assign", ":=") :: go rest
    | '"' :: rest =>
        let (body, tail) := (rest.takeWhile (· != '"'), rest.dropWhile (· != '"'))
        ("string", "\"" ++ String.ofList body ++ "\"") :: go (tail.drop 1)
    | '%' :: rest =>
        let (nm, tail) := (rest.takeWhile P.isIdentCont, rest.dropWhile P.isIdentCont)
        ("register", "%" ++ String.ofList nm) :: go tail
    | c :: rest =>
        if c.isDigit then
          let (ds, tail) := (rest.takeWhile Char.isDigit, rest.dropWhile Char.isDigit)
          ("number", c.toString ++ String.ofList ds) :: go tail
        else if P.isIdentStart c then
          let (w, tail) := (rest.takeWhile P.isIdentCont, rest.dropWhile P.isIdentCont)
          let word := c.toString ++ String.ofList w
          ((if keywords.contains word then "keyword" else ""), word) :: go tail
        else ("", c.toString) :: go rest

/-- **`.prl` text with ANSI colour.** -/
def highlight (src : String) : String :=
  (prlTokens src).foldl (fun acc t => acc ++ paint t.1 t.2) ""

/-- The CSS class one token class is written with; `none` where it carries none. The names are the
ones the decks and the website style — see `slides/src/paralever.css`. -/
def cssClass : String → Option String
  | "comment"  => some "t-com"
  | "keyword"  => some "t-kw"
  | "register" => some "t-reg"
  | "number"   => some "t-num"
  | "string"   => some "t-str"
  | "assign"   => some "t-asg"
  | _          => none

/-- The four characters that cannot stand for themselves inside an HTML element. -/
def escapeHtml (s : String) : String :=
  s.foldl (fun acc c => acc ++
    match c with
    | '&' => "&amp;"
    | '<' => "&lt;"
    | '>' => "&gt;"
    | '"' => "&quot;"
    | _   => c.toString) ""

/-- **`.prl` text as HTML**, each classed token in a span of its CSS class and everything escaped.
The caller supplies the stylesheet; `cssClass` fixes the names. -/
def highlightHtml (src : String) : String :=
  (prlTokens src).foldl (fun acc t => acc ++
    match cssClass t.1 with
    | some c => "<span class=\"" ++ c ++ "\">" ++ escapeHtml t.2 ++ "</span>"
    | none   => escapeHtml t.2) ""

/-- The scan loses nothing: the tokens' text is the input. -/
private def rejoin (src : String) : String := (prlTokens src).foldl (fun acc t => acc ++ t.2) ""

#guard rejoin "buf A[2] = 1, 2\n%k := 10  -- a note\nprint A" == "buf A[2] = 1, 2\n%k := 10  -- a note\nprint A"
#guard rejoin "parfor i in 2 { x[i] := %v * 3 } :: \"go\"" == "parfor i in 2 { x[i] := %v * 3 } :: \"go\""

-- every class the scan emits has a CSS name, and plain text has none
#guard (prlTokens "%k := 10 -- c").map (fun t => (cssClass t.1).getD "-")
         == ["t-reg", "-", "t-asg", "-", "t-num", "-", "t-com"]
#guard highlightHtml "x[0] := 7" ==
  "x[<span class=\"t-num\">0</span>] <span class=\"t-asg\">:=</span> <span class=\"t-num\">7</span>"
#guard escapeHtml "a < b & c > \"d\"" == "a &lt; b &amp; c &gt; &quot;d&quot;"

end Paralever.Lang
