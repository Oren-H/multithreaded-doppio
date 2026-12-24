/-
bytes_parts.lean: writes the theorems that the sections of the binary hold the two texts it was linked from.

`Laid tables L s o ds o'` (Doppio/Bytes/Fast.lean) says that the directives `ds` are what the section `s` holds from the
offset `o` to the offset `o'`, and that they are all tables or all code. Lean's kernel checks it by evaluation
(`Laid.of_fast`), one part of a text at a time. The
parts are the lists that the reader of the assembly declares: the code of a file, or its segments of 256 directives
when the file is longer; the same for the tables. This script finds the parts in the environment, runs the walk once
to learn where each part starts and ends, and writes into Doppio/Bytes/Binary/Parts/

  Code<k>.lean, Rodata<k>.lean, Start<k>.lean, StartRodata<k>.lean   one theorem for each part
  All.lean                                                          the parts put together, up to the four texts

Nothing here is trusted: a wrong offset or a wrong name gives a file that Lean refuses.

usage, from the top of the repository, after checker/maker/bytes_layer.py and the build of the modules imported below:

    lake env lean checker/maker/bytes_parts.lean

The environment variable DOPPIO_PARTS_OUT names another folder to write into.

checker/bytes-layer.sh runs all the steps.
-/
import Doppio.Bytes.Fast
import Doppio.Bytes.Binary.Data
import Doppio.Bytes.Binary.Symbols
import Doppio.Bytes.Binary.Texts

open Lean Meta Kraken.X64 Doppio.Bytes

namespace BytesParts

/-- **One text over one section.** -/
structure Job where
  /-- The section, by its name in Lean, and its value. -/
  sec : String
  s : Section
  /-- The name of the text (an abbreviation of `Texts.lean`). -/
  text : Name
  /-- The name of the files (`Code` gives `Code00.lean`, ...). -/
  kind : String
  /-- It is a text of tables: its lists have no compiled code (the reader leaves it out), and the size of a part is read
  from its terms. -/
  tables : Bool
  /-- How many files the parts go into. The number does not depend on the text, so that the files of another binary
  replace these and none is left over. -/
  files : Nat
  /-- The last theorem: its name, and where the text ends (`none`: at the end of the section). -/
  thm : String
  /-- The end of the text as the last theorem writes it. -/
  stop : String

def jobs : List Job := [
  { sec := "text", s := Binary.text, text := ``Binary.checkerCode, kind := "Code", tables := false, files := 32,
    thm := "checkerCode_laid", stop := "textSegment.filesz" },
  { sec := "rodata", s := Binary.rodata, text := ``Binary.checkerRodata, kind := "Rodata", tables := true, files := 32,
    thm := "checkerRodata_laid", stop := "rodataSegment.filesz" },
  { sec := "startText", s := Binary.startText, text := ``Binary.startCode, kind := "Start", tables := false, files := 1,
    thm := "startCode_laid", stop := "osStart" },
  { sec := "startRodata", s := Binary.startRodata, text := ``Binary.startTables, kind := "StartRodata", tables := true, files := 1,
    thm := "startTables_laid", stop := "startRodataSegment.filesz" }]

/-- The value of a constant: a list literal (`lit`: a part), or a tree of `++` over constants (`named`). -/
inductive T where
  | lit (c : Name) (len : Nat)
  | named (c : Name) (t : T)
  | app (a b : T)
  deriving Inhabited

partial def shape (e : Expr) : MetaM T := do
  if e.isAppOfArity ``List.append 3 then
    return .app (← shape e.appFn!.appArg!) (← shape e.appArg!)
  let .const c _ := e | throwError "bytes_parts: neither a constant nor an append: {e}"
  let some v := (← getEnv).find? c >>= (·.value?) | throwError "bytes_parts: {c} has no value"
  if v.isAppOfArity ``List.append 3 || v.isConst then
    return .named c (← shape v)
  let some (_, xs) := v.listLit? | throwError "bytes_parts: {c} is not a list literal"
  return .lit c xs.length

/-- A part of a text: its constant, its directives, its offsets. -/
structure Part where
  c : Name
  len : Nat
  o : Nat
  o' : Nat
  deriving Inhabited

/-- The number of bytes that a line of a table takes. -/
unsafe def lineSize (d : Expr) : MetaM Nat := do
  if d.isAppOfArity ``Kraken.Directive.label 3 then return 0
  if d.isAppOfArity ``Kraken.Directive.word 4 then
    if let some n := d.appFn!.appArg!.nat? then return n
  match ← evalExpr Directive (mkConst ``Directive) d with
  | .byteArray arr => return arr.size
  | _ => throwError "bytes_parts: not a line of a table: {d}"

/-- The offset after the part `c`, laid over the section of the job from the offset `o`. -/
unsafe def endOf (j : Job) (o : Nat) (c : Name) : MetaM Nat := do
  if j.tables then
    let some (_, ds) := (← getEnv).find? c >>= (·.value?) >>= (·.listLit?) | throwError "bytes_parts: {c} is no list"
    return o + (← ds.foldlM (fun n d => return n + (← lineSize d)) 0)
  let ds ← evalConst Program c
  let rest := j.s.file.size - (j.s.offset + o)
  for m in [min 8192 rest, rest] do
    if let some o' := @walkFast Binary.labels false j.s.addr (j.s.window o m) o ds then return o'
  throwError "bytes_parts: {c} is not what the section `{j.sec}` holds from the offset {o} on"

/-- The parts of `t` in order, the theorem of every named tree, and the proof term of `t`. `pre` is the prefix of the
theorems' names. -/
unsafe def spans (j : Job) (pre : String) (t : T) (o : Nat) (parts : Array Part) (trees : Array (Name × Nat × Nat × String)) :
    MetaM (Nat × Array Part × Array (Name × Nat × Nat × String) × String) := do
  match t with
  | .lit c len =>
    let o' ← endOf j o c
    return (o', parts.push ⟨c, len, o, o'⟩, trees, s!"{pre}{parts.size}")
  | .app a b =>
    let (o₁, parts, trees, pa) ← spans j pre a o parts trees
    let (o₂, parts, trees, pb) ← spans j pre b o₁ parts trees
    return (o₂, parts, trees, s!"(.append {pa} {pb})")
  | .named c t =>
    let (o', parts, trees, p) ← spans j pre t o parts trees
    return (o', parts, trees.push (c, o, o', p), s!"{pre}T{trees.size}")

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

/-- The reader's lists are declared without their values in the public part of their modules, so a file that evaluates
them imports those modules whole. -/
def header (title what : String) (imports whole : Array Name) : String :=
  "module\n\n" ++ String.join (imports.toList.map fun m => s!"public import {m}\n") ++
  String.join (whole.toList.map fun m => s!"import all {m}\n") ++
  "\n/-!\n# " ++ title ++ "\n\n" ++ wrap "" what ++ "\n\nWritten by `checker/maker/bytes_parts.lean`; not to be edited.\n-/\n\n" ++
  "public section\n\nnamespace Doppio.Bytes.Binary\n\n"

/-- Cuts the parts into `n` files of about the same number of directives: the numbers of the first part of each and of
the part after its last. -/
def files (parts : Array Part) (n : Nat) : Array (Nat × Nat) := Id.run do
  let total := parts.foldl (· + ·.len) 0
  let mut out : Array (Nat × Nat) := #[]
  let mut first := 0
  let mut done := 0
  for h : k in [0:parts.size] do
    done := done + parts[k].len
    if out.size + 1 < n && done * n ≥ total * (out.size + 1) then
      out := out.push (first, k + 1)
      first := k + 1
  out := out.push (first, parts.size)
  while out.size < n do out := out.push (parts.size, parts.size)
  return out

def two (k : Nat) : String := if k < 10 then s!"0{k}" else toString k

/-- Writes the file unless it holds this text already (Lake looks at the time of a file). -/
def put (f : System.FilePath) (text : String) : IO Unit := do
  let same ← if ← f.pathExists then (· == text) <$> IO.FS.readFile f else pure false
  unless same do IO.FS.writeFile f text

unsafe def run (out : System.FilePath) : MetaM Unit := do
  IO.FS.createDirAll out
  let mut modules : Array Name := #[`Doppio.Bytes.Binary.Routines]
  let mut all := ""
  let mut whole : Array Name := #[]
  for j in jobs do
    let pre := (j.kind.take 1).toString.toLower ++ (j.kind.drop 1).toString
    let (stop, parts, trees, _) ← spans j pre (← shape (.const j.text [])) 0 #[] #[]
    -- the modules that declare the parts
    let env ← getEnv
    let modOf (c : Name) : Name := (env.getModuleIdxFor? c).map (env.header.moduleNames[·]!) |>.getD .anonymous
    let mods := parts.foldl (fun ms p => if ms.contains (modOf p.c) then ms else ms.push (modOf p.c)) #[]
    let fs := files parts j.files
    for h : k in [0:fs.size] do
      let (a, b) := fs[k]
      let name := j.kind ++ two k
      let body := String.join ((List.range (b - a)).map fun i =>
        let p := parts[a + i]!
        s!"theorem {pre}{a + i} : Laid {j.tables} labels {j.sec} {p.o} {p.c} {p.o'} :=\n  .of_fast binary_wf (by decide +kernel)\n\n")
      let what := s!"The parts from {a} on, before {b}, of the {parts.size} parts of `{j.text}`, laid over the section `{j.sec}`. " ++
        "Lean's kernel checks each theorem by evaluation."
      put (out / s!"{name}.lean")
        (header s!"A text over the bytes of its section: {name}" what
          #[`Doppio.Bytes.Fast, `Doppio.Bytes.Binary.Data, `Doppio.Bytes.Binary.Symbols, `Doppio.Bytes.Binary.Texts] mods ++ body ++
          "end Doppio.Bytes.Binary\n")
      modules := modules.push (`Doppio.Bytes.Binary.Parts ++ Name.mkSimple name)
    for m in mods.push (modOf (trees[0]!).1) do unless whole.contains m do whole := whole.push m
    all := all ++ s!"/-! ## `{j.text}`: {parts.size} parts, {parts.foldl (· + ·.len) 0} directives, {stop} bytes -/\n\n"
    for h : k in [0:trees.size] do
      let (c, o, o', p) := trees[k]
      all := all ++ s!"theorem {pre}T{k} : Laid {j.tables} labels {j.sec} {o} {c} {o'} :=\n  {wrap "  " p}\n\n"
    all := all ++ s!"theorem {j.thm} : Laid {j.tables} labels {j.sec} 0 {(j.text.componentsRev.head!)} {j.stop} :=\n" ++
      s!"  {pre}T{trees.size - 1}\n\n"
    IO.println s!"bytes_parts: {j.text}: {parts.size} parts in {fs.size} files, the bytes 0 to {stop} of {j.s.size}"
  put (out / "All.lean")
    (header "The texts over the bytes: the parts put together"
      ("The parts put together (`Laid.append`), in the shape in which the reader of the assembly puts its lists " ++
        "together: the code of every file from its segments, each text from its files.") modules whole ++ all ++
      "end Doppio.Bytes.Binary\n")
  IO.println s!"bytes_parts: {modules.size} files in {out}"

/-- The evaluation of the parts runs compiled code of this script only; nothing of it enters a theorem. -/
unsafe def runUnsafe : MetaM Unit := do
  run ((← IO.getEnv "DOPPIO_PARTS_OUT").getD "Doppio/Bytes/Binary/Parts")

@[implemented_by runUnsafe] opaque runAll : MetaM Unit

end BytesParts

#eval BytesParts.runAll
