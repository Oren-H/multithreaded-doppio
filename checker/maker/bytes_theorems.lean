/-
bytes_theorems.lean: writes the Lean files of the theorems about the parts of a text.

The theorems of Leap/Bytes say that a text, laid over a section of a binary, is what the section holds
(`Leap.Bytes.Holds`). Lean's kernel checks that by evaluation, one part of the text at a time. The parts are the
lists the reader of the assembly declares (`ConLecheX86.Text.Version5.fn.<file>`, or its segments `.seg<k>` of 256
directives when the file is longer; the same for the tables). This script finds the parts in the environment, runs
the layout once to learn at which offset each part starts and ends, and writes, for each binary of its table
`targets`:

  the binary of record   Leap/Bytes/Version5/Code<k>.lean, Rodata<k>.lean      Leap/Bytes/Version5.lean
  leap-asm               Leap/Bytes/LeapAsm/Parts/Code<k>.lean, Rodata<k>.lean,
                         Start<k>.lean, StartRodata<k>.lean                    Leap/Bytes/LeapAsm/Parts.lean

In a folder: one theorem per part, proved by `decide +kernel` (the tables through `Holds.of_fast`). In the file
beside it: the parts put together, up to the whole texts.

Nothing here is trusted: a wrong offset or a wrong name gives a file that Lean refuses.

usage, from the top of the repository, after `lake build Leap.Bytes` (or of the modules this file imports):

    lake env lean checker/maker/bytes_theorems.lean

The environment variable LEAP_BYTES_OUT names another folder to write into (default: the repository's own
folders); checker/bytes.sh uses it to compare what the script writes with the files as they are.
-/
import Lean
import Leap.Asm
import Leap.Start.Text
import Leap.Bytes.Walk
import Leap.Bytes.Labels
import Leap.Bytes.Binary.Text
import Leap.Bytes.Binary.Rodata
import Leap.Bytes.LeapAsm.Labels
import Leap.Bytes.LeapAsm.StartText
import Leap.Bytes.LeapAsm.StartRodata
import Leap.Bytes.LeapAsm.Text
import Leap.Bytes.LeapAsm.Rodata

open Lean Meta Leap.Bytes

namespace BytesTheorems

/-- The namespace of the texts. A theorem about a text has the text's name with this prefix replaced by the
prefix of its binary (`Target.thmNs`). -/
def textNs : Name := `ConLecheX86.Text

/-- **One text over one section.** -/
structure Job where
  /-- The section as the theorems write it, and its value. -/
  sec : String
  s : Section
  /-- The text: its name and its value. -/
  root : Name
  ds : Program
  /-- Directives to a file of part theorems (a part is never cut): some tens of seconds of kernel time. -/
  per : Nat
  /-- The name of the files (`Code` gives `Code00.lean`, ...). -/
  kind : String
  /-- The module of the section's data, and the modules of the text (imported whole, see `header`). -/
  dataModule : String
  textModules : List String
  /-- A text of tables is checked the fast way (`Holds.of_fast`: a data word compared as a number). -/
  tables : Bool
  /-- The text ends at the last byte of the section. -/
  toEnd : Bool

/-- **A binary**: its labels, the prefix of its theorems, where its files go, and its texts. -/
structure Target where
  what : String
  labels : Kraken.Labels
  labelsName : String
  labelsModule : String
  thmNs : Name
  dir : String
  module : String
  together : String
  jobs : List Job

def version5 : List String := ["Leap.Asm", "Leap.AsmPinData"]

def targets : List Target := [
  { what := "the binary of record", labels := Binary.labels, labelsName := "Binary.labels",
    labelsModule := "Leap.Bytes.Labels", thmNs := `Leap.Bytes, dir := "Leap/Bytes/Version5",
    module := "Leap.Bytes.Version5",
    together := "every file's code from its segments, `code` from the files, `rodata` from its three parts.",
    jobs := [
      { sec := "Binary.text", s := Binary.text, root := textNs ++ `Version5.code,
        ds := ConLecheX86.Text.Version5.code, per := 2600, kind := "Code",
        dataModule := "Leap.Bytes.Binary.Text", textModules := version5, tables := false, toEnd := true },
      { sec := "Binary.rodata", s := Binary.rodata, root := textNs ++ `Version5.rodata,
        ds := ConLecheX86.Text.Version5.rodata, per := 30000, kind := "Rodata",
        dataModule := "Leap.Bytes.Binary.Rodata", textModules := version5, tables := true, toEnd := true }] },
  { what := "the binary `leap-asm`", labels := LeapAsm.labels, labelsName := "LeapAsm.labels",
    labelsModule := "Leap.Bytes.LeapAsm.Labels", thmNs := `Leap.Bytes.LeapAsm, dir := "Leap/Bytes/LeapAsm/Parts",
    module := "Leap.Bytes.LeapAsm.Parts",
    together := "every file's code from its segments, each `code` from its files, each `rodata` from its parts.",
    jobs := [
      { sec := "LeapAsm.text", s := LeapAsm.text, root := textNs ++ `Version5.code,
        ds := ConLecheX86.Text.Version5.code, per := 2600, kind := "Code",
        dataModule := "Leap.Bytes.LeapAsm.Text", textModules := version5, tables := false, toEnd := true },
      { sec := "LeapAsm.rodata", s := LeapAsm.rodata, root := textNs ++ `Version5.rodata,
        ds := ConLecheX86.Text.Version5.rodata, per := 30000, kind := "Rodata",
        dataModule := "Leap.Bytes.LeapAsm.Rodata", textModules := version5, tables := true, toEnd := true },
      -- the start code ends where the six routines of checker/start/os.s begin, before the end of `.text`
      { sec := "LeapAsm.startText", s := LeapAsm.startText, root := textNs ++ `Start.code,
        ds := ConLecheX86.Text.Start.code, per := 2600, kind := "Start",
        dataModule := "Leap.Bytes.LeapAsm.StartText", textModules := ["Leap.Start.Text"], tables := false,
        toEnd := false },
      { sec := "LeapAsm.startRodata", s := LeapAsm.startRodata, root := textNs ++ `Start.rodata,
        ds := ConLecheX86.Text.Start.rodata, per := 30000, kind := "StartRodata",
        dataModule := "Leap.Bytes.LeapAsm.StartRodata", textModules := ["Leap.Start.Text"], tables := true,
        toEnd := true }] }]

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

def thmName (thmNs : Name) (c : Name) : Name := c.replacePrefix textNs thmNs

/-- A part or a named tree with the directives it spans: `[i, j)`. -/
structure Span where
  c : Name
  i : Nat
  j : Nat
  deriving Inhabited

/-- The parts in order and the named trees (inner first), each with its span; the proof term of `t`. -/
partial def spans (ns : Name) (t : T) (i : Nat) (parts named : Array Span) (terms : Array (Span × String)) :
    Nat × Array Span × Array Span × Array (Span × String) × String :=
  match t with
  | .lit c len => (i + len, parts.push ⟨c, i, i + len⟩, named, terms, toString (thmName ns c))
  | .app a b =>
    let (j, parts, named, terms, pa) := spans ns a i parts named terms
    let (k, parts, named, terms, pb) := spans ns b j parts named terms
    (k, parts, named, terms, s!"(.append {pa} {pb})")
  | .named c t =>
    let (j, parts, named, terms, p) := spans ns t i parts named terms
    (j, parts, named.push ⟨c, i, j⟩, terms.push (⟨c, i, j⟩, p), toString (thmName ns c))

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
def header (title what : String) (imports whole : Array String) : String :=
  "module\n\n" ++ String.join (imports.toList.map fun m => s!"public import {m}\n") ++
  String.join (whole.toList.map fun m => s!"import all {m}\n") ++
  "\n/-!\n# " ++ title ++ "\n\nWritten by `checker/maker/bytes_theorems.lean`; not to be edited (`checker/bytes.sh` " ++
  "compares it with what the\nscript writes).\n\n" ++ wrap "" what ++ "\n-/\n\npublic section\n\nopen Leap.Bytes\n\n"

def statement (t : Target) (sec : String) (offs : Array Nat) (sp : Span) : String :=
  s!"theorem {thmName t.thmNs sp.c} :\n    Holds {t.labelsName} {sec} {offs[sp.i]!} {sp.c} {offs[sp.j]!}"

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

def count (n : Nat) : String := if n == 1 then "1 part" else s!"{n} parts"

def run : MetaM Unit := do
  let out : System.FilePath := (← IO.getEnv "LEAP_BYTES_OUT").getD "."
  for t in targets do
    let dir := out / t.dir
    IO.FS.createDirAll dir
    let mut modules : Array String := #[]
    let mut whole : String := ""
    let mut wholeModules : Array String := #[]
    for j in t.jobs do
      let some offs := offsets t.labels j.s j.ds
        | throwError "bytes_theorems: {j.root} is not what the section {j.s.name} of {t.what} holds"
      let last := offs[offs.size - 1]!
      if j.toEnd && last != j.s.size then
        throwError "bytes_theorems: {j.root} ends at {last}, the section {j.s.name} of {t.what} at {j.s.size}"
      let tree ← shape (.const j.root [])
      let (n, parts, _, terms, _) := spans t.thmNs tree 0 #[] #[] #[]
      unless n + 1 == offs.size do
        throwError "bytes_theorems: {j.root}: {n} directives in its parts, {offs.size - 1} in it"
      let fs := files parts j.per
      -- the tables are checked the fast way, the code directly
      let (walkModule, proof) := if j.tables then ("Leap.Bytes.Fast", " :=\n  .of_fast (by decide +kernel)")
        else ("Leap.Bytes.Walk", " := by\n  decide +kernel")
      for h : k in [0:fs.size] do
        let name := s!"{j.kind}{two k}"
        let body := "\n\n".intercalate (fs[k].toList.map fun sp => statement t j.sec offs sp ++ proof)
        let what := s!"Parts of `{j.root}` over the section `{j.s.name}` of {t.what}: {count fs[k].size}, " ++
          s!"the directives {fs[k][0]!.i} to {fs[k][fs[k].size - 1]!.j} of {n}. Each theorem is checked by " ++
          "Lean's kernel by evaluation."
        IO.FS.writeFile (dir / s!"{name}.lean")
          (header s!"The text over the bytes: file {k + 1} of {fs.size} of `{j.root}`" what
            #[j.textModules.head!, walkModule, t.labelsModule, j.dataModule] j.textModules.toArray ++ body ++ "\n")
        modules := modules.push s!"{t.module}.{name}"
      for m in j.textModules do
        unless wholeModules.contains m do wholeModules := wholeModules.push m
      whole := whole ++ s!"/-! ## `{j.root}`: {count parts.size}, {n} directives, {last} bytes -/\n\n" ++
        "\n\n".intercalate (terms.toList.map fun (sp, p) => statement t j.sec offs sp ++ " :=\n  " ++ wrap "    " p) ++
        "\n\n"
      IO.println (s!"bytes_theorems: {t.what}: {j.root} over {j.s.name}: {n} directives in {count parts.size}, " ++
        s!"the bytes 0 to {last} of {j.s.size}")
    let what := s!"The parts of `{t.dir}/` put together (`Holds.append`), in the shape in which the reader of " ++
      "the assembly\nputs its lists together: " ++ t.together
    IO.FS.writeFile (out / s!"{t.dir}.lean")
      (header "The text over the bytes: the parts put together" what modules wholeModules ++
        whole.trimAsciiEnd.toString ++ "\n")
    IO.println s!"bytes_theorems: wrote {modules.size} files under {dir} and {out / s!"{t.dir}.lean"}"

end BytesTheorems

#eval BytesTheorems.run
