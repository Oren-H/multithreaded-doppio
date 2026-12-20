/-
bytes_theorems.lean: writes the Lean files under Leap/Bytes/Version5/ and Leap/Bytes/Version5.lean.

The theorems of Leap/Bytes say that the text of the checker, laid over the two written sections of the binary of
record, is what the sections hold (`Leap.Bytes.Holds`). Lean's kernel checks that by evaluation, one part of the
text at a time. The parts are the lists the reader of the assembly declares (`ConLecheX86.Text.Version5.fn.<file>`,
or its segments `.seg<k>` of 256 directives when the file is longer; the same for the tables). This script finds
the parts in the environment, runs the layout once to learn at which offset each part starts and ends, and writes

  Leap/Bytes/Version5/Code<k>.lean, Rodata<k>.lean   one theorem per part, proved by `decide +kernel`
                                                     (the tables through `Holds.of_fast`)
  Leap/Bytes/Version5.lean                           the parts put together, up to `code` and `rodata`

Nothing here is trusted: a wrong offset or a wrong name gives a file that Lean refuses.

usage, from the top of the repository, after `lake build Leap.Asm Leap.Bytes.Fast Leap.Bytes.Labels
Leap.Bytes.Binary.Text Leap.Bytes.Binary.Rodata`:

    lake env lean checker/maker/bytes_theorems.lean

The environment variable LEAP_BYTES_OUT names another folder to write into (default: the repository's own
folders); checker/bytes.sh uses it to compare what the script writes with the files as they are.
-/
import Lean
import Leap.Asm
import Leap.Bytes.Walk
import Leap.Bytes.Labels
import Leap.Bytes.Binary.Text
import Leap.Bytes.Binary.Rodata

open Lean Meta Leap.Bytes

namespace BytesTheorems

/-- The text set the theorems are about, and the prefix its theorems get in place of `ConLecheX86.Text`. -/
def textNs : Name := `ConLecheX86.Text
def setName : Name := textNs ++ `Version5
def thmNs : Name := `Leap.Bytes

/-- Directives to a file of part theorems (a part is never cut): some tens of seconds of kernel time. -/
def codeFile : Nat := 2600
def rodataFile : Nat := 30000

/-- The value of a constant: a list literal (`lit`: a part), or a tree of `++` over constants (`named`). -/
inductive T where
  | lit (c : Name) (len : Nat)
  | named (c : Name) (t : T)
  | app (a b : T)
  deriving Inhabited

partial def shape (e : Expr) : MetaM T := do
  if e.isAppOfArity ``List.append 3 then
    return .app (← shape e.appFn!.appArg!) (← shape e.appArg!)
  let .const c _ := e | throwError "bytes_theorems: neither a constant nor an append: {e}"
  let some v := (← getEnv).find? c >>= (·.value?) | throwError "bytes_theorems: {c} has no value"
  if v.isAppOfArity ``List.append 3 || v.isConst then
    return .named c (← shape v)
  let some (_, xs) := v.listLit? | throwError "bytes_theorems: {c} is not a list literal"
  return .lit c xs.length

/-- The offset before every directive of `ds` and after the last, laid over `s` from 0. -/
def offsets (L : Kraken.Labels) (s : Section) (ds : Program) : Option (Array Nat) := Id.run do
  let mut o := 0
  let mut out := #[0]
  for d in ds do
    match @step L s o d with
    | some o' => o := o'; out := out.push o'
    | none => return none
  return some out

def thmName (c : Name) : Name := c.replacePrefix textNs thmNs

/-- A part or a named tree with the directives it spans: `[i, j)`. -/
structure Span where
  c : Name
  i : Nat
  j : Nat
  deriving Inhabited

/-- The parts in order and the named trees (inner first), each with its span; the proof term of `t`. -/
partial def spans (t : T) (i : Nat) (parts named : Array Span) (terms : Array (Span × String)) :
    Nat × Array Span × Array Span × Array (Span × String) × String :=
  match t with
  | .lit c len => (i + len, parts.push ⟨c, i, i + len⟩, named, terms, toString (thmName c))
  | .app a b =>
    let (j, parts, named, terms, pa) := spans a i parts named terms
    let (k, parts, named, terms, pb) := spans b j parts named terms
    (k, parts, named, terms, s!"(.append {pa} {pb})")
  | .named c t =>
    let (j, parts, named, terms, p) := spans t i parts named terms
    (j, parts, named.push ⟨c, i, j⟩, terms.push (⟨c, i, j⟩, p), toString (thmName c))

/-- `s` cut into lines of at most 116 characters at its blanks, each line after the first indented by `ind`. -/
def wrap (ind : String) (s : String) : String := Id.run do
  let mut lines : Array String := #[]
  let mut cur := ""
  for w in s.splitOn " " do
    if cur.isEmpty then cur := w
    else if cur.length + 1 + w.length > 116 - (if lines.isEmpty then 0 else ind.length) then
      lines := lines.push cur; cur := w
    else cur := cur ++ " " ++ w
  lines := lines.push cur
  return ("\n" ++ ind).intercalate lines.toList

/-- The reader's lists are declared without their values in the public part of their modules, so a file that
evaluates them imports those modules whole (`import all`), as `Leap/Asm.lean` does with the pin data. -/
def header (title what : String) (imports : Array String) : String :=
  "module\n\n" ++ String.join (imports.toList.map fun m => s!"public import {m}\n") ++
  "import all Leap.Asm\nimport all Leap.AsmPinData\n" ++
  "\n/-!\n# " ++ title ++ "\n\nWritten by `checker/maker/bytes_theorems.lean`; not to be edited (`checker/bytes.sh` " ++
  "compares it with what the\nscript writes).\n\n" ++ wrap "" what ++ "\n-/\n\npublic section\n\nopen Leap.Bytes\n\n"

def statement (sec : String) (offs : Array Nat) (sp : Span) : String :=
  s!"theorem {thmName sp.c} :\n    Holds Binary.labels Binary.{sec} {offs[sp.i]!} {sp.c} {offs[sp.j]!}"

/-- Cuts the parts into files of about `per` directives. -/
def files (parts : Array Span) (per : Nat) : Array (Array Span) := Id.run do
  let mut out : Array (Array Span) := #[]
  let mut cur : Array Span := #[]
  let mut n := 0
  for sp in parts do
    if n > 0 && n + (sp.j - sp.i) > per then
      out := out.push cur; cur := #[]; n := 0
    cur := cur.push sp
    n := n + (sp.j - sp.i)
  if !cur.isEmpty then out := out.push cur
  return out

def two (k : Nat) : String := if k < 10 then s!"0{k}" else toString k

def run : MetaM Unit := do
  let out : System.FilePath := (← IO.getEnv "LEAP_BYTES_OUT").getD "."
  let dir := out / "Leap" / "Bytes" / "Version5"
  IO.FS.createDirAll dir
  let mut modules : Array String := #[]
  let mut whole : String := ""
  -- the tables are checked the fast way (`Holds.of_fast`: a data word compared as a number), the code directly
  for (sec, root, per, kind, data, walkModule, proof, s, ds) in
      [("text", setName ++ `code, codeFile, "Code", "Text", "Leap.Bytes.Walk", " := by\n  decide +kernel",
        Binary.text, ConLecheX86.Text.Version5.code),
       ("rodata", setName ++ `rodata, rodataFile, "Rodata", "Rodata", "Leap.Bytes.Fast",
        " :=\n  .of_fast (by decide +kernel)", Binary.rodata, ConLecheX86.Text.Version5.rodata)] do
    let some offs := offsets Binary.labels s ds
      | throwError "bytes_theorems: {root} is not what the section {s.name} holds"
    unless offs[offs.size - 1]! == s.size do
      throwError "bytes_theorems: {root} ends at {offs[offs.size - 1]!}, the section {s.name} at {s.size}"
    let t ← shape (.const root [])
    let (n, parts, _, terms, _) := spans t 0 #[] #[] #[]
    unless n + 1 == offs.size do throwError "bytes_theorems: {root}: {n} directives in its parts, {offs.size - 1} in it"
    let fs := files parts per
    for h : k in [0:fs.size] do
      let name := s!"{kind}{two k}"
      let body := "\n\n".intercalate (fs[k].toList.map fun sp => statement sec offs sp ++ proof)
      let what := s!"Parts of `{root}` over the section `{s.name}` of the binary of record: {fs[k].size} " ++
        s!"parts, the directives {fs[k][0]!.i} to {fs[k][fs[k].size - 1]!.j} of {n}. Each theorem is checked by " ++
        "Lean's kernel by evaluation."
      IO.FS.writeFile (dir / s!"{name}.lean")
        (header s!"The text over the bytes: file {k + 1} of {fs.size} of `{root}`" what
          #["Leap.Asm", walkModule, "Leap.Bytes.Labels", s!"Leap.Bytes.Binary.{data}"] ++ body ++ "\n")
      modules := modules.push s!"Leap.Bytes.Version5.{name}"
    whole := whole ++ s!"/-! ## `{root}`: {parts.size} parts, {n} directives, {s.size} bytes -/\n\n" ++
      "\n\n".intercalate (terms.toList.map fun (sp, p) => statement sec offs sp ++ " :=\n  " ++ wrap "    " p) ++
      "\n\n"
    IO.println s!"bytes_theorems: {root}: {n} directives in {parts.size} parts, {fs.size} files, {s.size} bytes"
  let what := "The parts of `Leap/Bytes/Version5/` put together (`Holds.append`), in the shape in which the reader of " ++
    "the assembly\nputs its lists together: every file's code from its segments, `code` from the files, `rodata` " ++
    "from its three parts."
  IO.FS.writeFile (out / "Leap" / "Bytes" / "Version5.lean")
    (header "The text over the bytes: the parts put together" what modules ++ whole.trimAsciiEnd.toString ++ "\n")
  IO.println s!"bytes_theorems: wrote {modules.size} files under {dir} and {out / "Leap" / "Bytes" / "Version5.lean"}"

end BytesTheorems

#eval BytesTheorems.run
