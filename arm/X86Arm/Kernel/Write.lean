import X86Arm.Kernel.Fast
import X86Arm.Kernel.Annotate

/-!
# Writes the theorems that Lean's kernel checks

`x86arm --kernel` (`arm/kernel.sh`) writes one theorem for each part of the program (`Laid.of_code`, `Laid.of_data`), and
then the file that puts them together (`whole`). The parts are the lists that the release's reader of assembly text
declares (`AsmRead/Read.lean`): the code of a file, in segments of 256 directives when it is longer, and the same for the
tables. NOTHING HERE IS TRUSTED: a wrong place, a wrong flag or a wrong name gives a file that Lean refuses.
-/

namespace X86Arm.Kernel

open Doppio (File Segment)

/-- The name of a list that the reader declares, as the tree of its parts. -/
inductive Shape where
  | lit (name : String) (ds : Array XDir)
  | named (name : String) (s : Shape)
  | app (a b : Shape)
  deriving Inhabited

/-- `joinBalanced` of the reader. -/
partial def join (xs : Array Shape) : Shape :=
  if xs.size == 0 then .lit "([] : X86Arm.XProg)" #[]
  else if xs.size == 1 then xs[0]!
  else .app (join (xs.extract 0 (xs.size / 2))) (join (xs.extract (xs.size / 2) xs.size))

/-- `declareList` of the reader. -/
def list (name : String) (ds : Array XDir) : Shape :=
  if ds.size ≤ 256 then .lit name ds
  else .named name (join ((Array.range ((ds.size + 255) / 256)).map fun k =>
    .lit s!"{name}.seg{k}" (ds.extract (256 * k) (256 * (k + 1)))))

/-- A theorem about a part. -/
structure Part where
  name : String
  text : String
  size : Nat

/-- What has been found out so far. -/
structure Found where
  i : Nat := 0
  a : Nat := 0
  n : Nat := 0
  /-- The number of the x86-64 directive. -/
  k : Nat := 0
  labels : Array (Nat × Nat) := #[]
  parts : Array Part := #[]
  trees : Array (String × String) := #[]

def codeOf (l : Live) : Nat := l.cf.toNat + 2 * l.zf.toNat + 4 * l.sf.toNat + 8 * l.of.toNat

def size : ADir → Nat
  | .instr _ => 4
  | .word n _ => n
  | .byteArray c => c.size
  | _ => 0

abbrev W := ExceptT String (StateM Found)

section
variable (live : Nat → Live) (L : LabelLive)

def step (d : ADir) : W Unit := do
  let s ← get
  if let .label l := d then
    let e := s.a + 4294967296 * s.i + 18446744073709551616 * codeOf ((L l).getD .none)
    set { s with i := s.i + 1, n := s.n + 1, labels := s.labels.push (Doppio.Bytes.nameKey l, e) }
  else set { s with i := s.i + 1, a := s.a + size d }

def place (s : Found) : String := s!"⟨{s.i}, 0x{String.ofList (Nat.toDigits 16 s.a)}, {s.n}⟩"

/-- The theorems of a list and the proof of the whole. `seg` is the name of its segment, `pre` the start of the names. -/
partial def write (tables : Bool) (pre seg : String) (t : Shape) : W String := do
  match t with
  | .lit name ds =>
    let s ← get
    let mut g := 0
    for j in [0:ds.size] do
      let some d := ds[j]? | break
      let some b := trDir L (live (s.k + j)) (live (s.k + j + 1)) d | throw s!"{name}: directive {j} is not translated"
      b.forM (step L)
      g := g + codeOf (live (s.k + j + 1)) * 2 ^ (4 * j)
    modify fun s => { s with k := s.k + ds.size }
    let u ← get
    let thm := s!"{pre}{s.parts.size}"
    let text := if tables then
        s!"theorem {thm} : Laid file labels ⟨{place s}, .none⟩\n    {name}\n    ⟨{place u}, .none⟩ :=\n" ++
        s!"  .of_data file_wf {seg}_data (by decide +kernel)\n\n"
      else
        s!"theorem {thm} : Laid file labels ⟨{place s}, liveOf {codeOf (live s.k)}⟩\n    {name}\n" ++
        s!"    ⟨{place u}, liveOf {codeOf (live u.k)}⟩ :=\n" ++
        s!"  .of_code file_wf {seg}_code (G := 0x{String.ofList (Nat.toDigits 16 g)}) (by decide +kernel)\n\n"
    modify fun s => { s with parts := s.parts.push ⟨thm, text, ds.size⟩ }
    return thm
  | .app a b => return s!"(.append {← write tables pre seg a} {← write tables pre seg b})"
  | .named name t =>
    let s ← get
    let p ← write tables pre seg t
    let u ← get
    let thm := s!"{pre}T{u.trees.size}"
    let flags (k : Nat) := if tables then ".none" else s!"liveOf {codeOf (live k)}"
    let text := s!"theorem {thm} : Laid file labels ⟨{place s}, {flags s.k}⟩\n    {name}\n    ⟨{place u}, {flags u.k}⟩ :=\n  {p}\n\n"
    set { u with trees := u.trees.push (thm, text) }
    return thm

/-- One of the four texts: its files, the last theorem. -/
def job (tables : Bool) (pre seg : String) (t : Shape) : W (Array Part × Array (String × String) × String) := do
  modify fun s => { s with parts := #[], trees := #[] }
  let p ← write live L tables pre seg t
  let s ← get
  return (s.parts, s.trees, p)

end

/-- Cuts the parts into `n` files of about the same number of directives. -/
def files (parts : Array Part) (n : Nat) : Array (Array Part) := Id.run do
  let total := parts.foldl (· + ·.size) 0
  let mut out := #[]
  let mut cur := #[]
  let mut done := 0
  for p in parts do
    cur := cur.push p
    done := done + p.size
    if out.size + 1 < n && done * n ≥ total * (out.size + 1) then
      out := out.push cur
      cur := #[]
  return out.push cur

def two (k : Nat) : String := if k < 10 then s!"0{k}" else toString k

/-- A search tree over sorted entries, in definitions of at most 63 entries. -/
partial def table (xs : Array (Nat × Nat)) (lo hi : Nat) (top : Bool) (defs : Array String) : String × Array String :=
  if lo ≥ hi then (".leaf", defs)
  else if top && hi - lo ≤ 63 then
    (s!"labels{defs.size}", defs.push (table xs lo hi false #[]).1)
  else
    let m := (lo + hi) / 2
    let (l, defs) := table xs lo m top defs
    let (r, defs) := table xs (m + 1) hi top defs
    let (k, e) := xs[m]?.getD (0, 0)
    (s!"(.node {k} {e}\n  {l} {r})", defs)

def header (title : String) (imports : List String) : String :=
  String.join (imports.map (s!"import {·}\n")) ++ s!"\n/-! # {title}\n\nWritten by `arm/kernel.sh`; not to be edited. -/\n\n" ++
  "namespace X86Arm.Binary\n\nopen X86Arm.Kernel\n\n"

def footer : String := "end X86Arm.Binary\n"

/-- The names of the texts, and the texts as the reader declares them. -/
structure Texts where
  start : Shape
  startRo : Shape
  code : Shape
  ro : Shape
  startName : String
  startRoName : String
  codeName : String
  roName : String

/-- **The files**, by name. `p` is the whole x86-64 program, `gs` the four segments of the file. -/
def writeAll (modules : List String) (t : Texts) (live : Nat → Live) (L : LabelLive) (gs : List Segment) (entry : Nat) :
    Except String (Array (String × String)) := do
  let [g0, g1, g2, g3] := gs | throw "the file has not four loaded segments"
  let run : W (Array (String × String)) := do
    let mut out : Array (String × String) := #[]
    let kinds := ["Start", "StartRodata", "Code", "Rodata"]
    let gap (g : Segment) : W Unit := modify fun s => { s with i := s.i + 1, k := s.k + 1, a := g.addr }
    modify fun s => { s with a := g0.addr }
    let r0 ← job live L false "start" "g0" t.start
    let s0 ← get
    for d in filled.flatten do step L d
    let s1 ← get
    modify fun s => { s with k := s.k + holes.length }
    gap g1
    let r1 ← job live L true "startRodata" "g1" t.startRo
    gap g2
    let r2 ← job live L false "code" "g2" t.code
    gap g3
    let r3 ← job live L true "rodata" "g3" t.ro
    let u ← get
    let base := ["X86ArmBinary.Data", "X86ArmBinary.Table"] ++ modules
    let mut mods := []
    let mut trees := ""
    for (kind, n, (parts, ts, _)) in kinds.zip ([1, 1, 32, 32].zip [r0, r1, r2, r3]) do
      let fs := files parts n
      for k in [0:n] do
        let name := kind ++ two k
        out := out.push (s!"{name}.lean", header s!"Parts of the program over the bytes: {name}" base ++
          String.join ((fs[k]?.getD #[]).map (·.text)).toList ++ footer)
        mods := s!"X86ArmBinary.{name}" :: mods
      trees := trees ++ String.join (ts.map (·.2)).toList
    let es := u.labels.qsort (·.1 < ·.1)
    let (top, defs) := table es 0 es.size true #[]
    out := out.push ("Table.lean", header "The labels: names as numbers, addresses, numbers of directives, live flags"
      ["X86Arm.Kernel.Fast"] ++
      String.join ((defs.mapIdx fun k d => s!"def labels{k} : Tree :=\n  {d}\n\n").toList) ++
      s!"def labels : Tree :=\n  {top}\n\n" ++ footer)
    let some armStart := u.labels.find? (·.1 == Doppio.Bytes.nameKey "_arm_start") | throw "no _arm_start"
    unless armStart.2 % 4294967296 == entry do throw "the file does not start at _arm_start"
    out := out.push ("All.lean", header "The parts put together" (base ++ mods.reverse) ++
      "set_option maxRecDepth 100000\n\n" ++ trees ++
      s!"theorem routines : Cells file labels.place {place s0} filled.flatten {place s1} :=\n" ++
      "  .of_arm file_wf g0_code (by decide +kernel)\n\n" ++
      "/-- **The file holds the program that `translateWhole` makes of the texts.** -/\n" ++
      "theorem holds : ∃ live q pos, translateWhole live labels.live\n" ++
      s!"      {t.startName} {t.startRoName}\n      {t.codeName} {t.roName} = some q ∧\n" ++
      "    X86Arm.Bytes.Holds file q labels.place pos :=\n" ++
      s!"  whole (a := g0.addr) (b2 := g1.addr) (b3 := g2.addr) (b4 := g3.addr) {r0.2.2} routines (by decide +kernel) {r1.2.2} (by decide +kernel) {r2.2.2}\n" ++
      s!"    (by decide +kernel) {r3.2.2} (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)\n" ++
      s!"    ⟨{armStart.2 / 4294967296 % 4294967296}, by decide +kernel⟩ (by decide +kernel)\n\n" ++
      "#print axioms holds\n\n" ++ footer)
    return out
  match (run.run {}).run with
  | (.ok fs, _) => return fs
  | (.error e, _) => throw e

end X86Arm.Kernel
