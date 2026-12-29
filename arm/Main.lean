import X86Arm.Checker
import AsmRead.Dump
import Kraken.X64.Parser
import Kraken.X64.LabelSet
import Kraken.AArch64.Print

/-!
# `x86arm`: translate the checker's assembly files

    x86arm --whole OUT.s FILE.s ...

takes the files as ONE program (all code, then the read-only data), runs `translateText` on it once and writes the
result. That is the program of which `translateText_twoStep` speaks. The text is read in the form that the release's
theorem has it in (`AsmRead/Read.lean`); `check_text.sh` compares the two.

    x86arm --text OUT FILE.s ...

writes the directives that `--whole` translates, one a line.

    x86arm OUTDIR FILE.s ...

translates each file by itself, writes `OUTDIR/FILE.s` for each and `OUTDIR/FILE.s.labels` (below), and lists the
instructions that it cannot translate.

The live flags that this program finds are an annotation that `translate` checks. The reading and the printing of
assembly text are outside the theorem.
-/

open X86Arm

instance : Inhabited XDir := ⟨.label ""⟩

/-- The flags an instruction reads. -/
def uses {w} : XOp w → Live
  | .jcc cc _ | .setcc cc _ | .cmovcc cc _ _ => ((cond cc).map (·.1)).getD .none
  | .adc _ _ | .sbb _ _ => { cf := true }
  | _ => .none

/-- The flags that stay as they were. -/
def keeps {w} (live : Live) : XOp w → Live
  | .add .. | .adc .. | .sub .. | .sbb .. | .cmp .. | .neg .. | .test .. | .and .. | .or .. | .xor .. | .imul .. |
    .mul .. | .bsr .. | .div .. | .shl _ (.imm8 _) | .shr _ (.imm8 _) | .sar _ (.imm8 _) | .ret => .none
  | .inc .. | .dec .. => { cf := live.cf }
  | _ => live

def liveIn (L : LabelLive) (live : Live) : XDir → Live
  | .instr (.regular _ _ op) =>
    let t (l : String) := (L l).getD .none
    match op with
    | .jcc _ l => (uses op).union (live.union (t l))
    | .jmp (.rel (.sub (.label l) _)) => t l
    | .call (.rel (.sub (.label l) _)) => t l
    | op => (uses op).union (keeps live op)
  | .label _ => live
  | _ => .none

/-- Backwards over the program until nothing changes. -/
partial def analyse (p : Array XDir) (L : Std.HashMap String Live) : Array Live × Std.HashMap String Live := Id.run do
  let mut m := L
  let mut out := Array.replicate p.size Live.none
  let mut live := Live.none
  for j in [0:p.size] do
    let i := p.size - 1 - j
    live := liveIn (m[·]?) live p[i]!
    out := out.set! i live
    if let .label l := p[i]! then m := m.insert l live
  if m.toList.all fun (l, f) => L[l]? == some f then (out, m) else analyse p m

inductive Item | keep (s : String) | dir

/-- The lines that name sections and symbols go through; the others are for Kraken's parser. -/
def classify (l : String) : Option Item :=
  let l := l.trimAscii.toString
  if l.isEmpty || l.startsWith "#" then none
  else if l.startsWith "." && !l.endsWith ":" then some (.keep l)
  else some .dir

def showDir : ADir → String
  -- GNU as reads `adr x30, #12` as an absolute address
  | .instr ⟨.W64, .ADR _ (.int64 12)⟩ => "adr x30, .+12"
  | d => toString d

/-- Kraken's parser, in parts: its recursion is as deep as its text is long. -/
def parseLines (src : Array String) : IO (List XDir) := do
  let mut prog : Array XDir := #[]
  for k in [0:src.size / 1000 + 1] do
    let part := src.extract (1000 * k) (1000 * (k + 1))
    -- the parser refuses a text of labels only
    if part.all (·.trimAscii.toString.endsWith ":") then
      prog := prog ++ part.map fun l => .label (l.trimAscii.toString.dropEnd 1).toString
    else
      prog := prog ++ (← Kraken.X64.Parser.parse ("\n".intercalate part.toList)).toArray
  if prog.size != src.size then throw (.userError s!"{src.size} lines and {prog.size} directives")
  return prog.toList

def number (s : String) : Option Int :=
  if s.startsWith "0x" then
    let ds := (s.drop 2).toString.toLower.toList
    if ds.isEmpty then none else ds.foldlM (init := (0 : Int)) fun n c =>
      if c.isDigit then some (16 * n + (c.toNat - '0'.toNat : Nat))
      else if 'a' ≤ c && c ≤ 'f' then some (16 * n + (c.toNat - 'a'.toNat + 10 : Nat)) else none
  else s.toInt?

/-- A data directive of one number. -/
def dataWord (l : String) : Option XDir := do
  let ws := (l.replace "\t" " ").splitOn " " |>.filter (· != "")
  let [d, v] := ws | none
  let n ← match d with | ".quad" => some 8 | ".long" => some 4 | ".short" => some 2 | ".byte" => some 1 | _ => none
  return .word n (.int64 (.ofInt (← number v)))

/-- The code and the read-only data of one file. A line that is not known is an error. -/
def readFile (f : String) : IO (Array XDir × Array XDir) := do
  let mut code : Array String := #[]
  let mut ro : Array XDir := #[]
  let mut inCode := true
  for l in ← IO.FS.lines f do
    let l := (((l.splitOn "#").headD "").trimAscii).toString
    let w := (((l.replace "\t" " ").splitOn " ").headD "")
    if l.isEmpty || [".globl", ".type", ".size"].contains w then continue
    else if l == ".text" then inCode := true
    else if l == ".section .rodata" then inCode := false
    else if inCode then
      if l.startsWith "." && !l.endsWith ":" then throw (.userError s!"{f}: {l}")
      code := code.push l
    else if l.endsWith ":" then ro := ro.push (.label (l.dropEnd 1).toString)
    else if l == ".p2align 3" then ro := ro.push (.align 8 none)
    else match dataWord l with
      | some d => ro := ro.push d
      | none => throw (.userError s!"{f}: {l}")
  try return ((← parseLines code).toArray, ro)
  catch e => throw (.userError s!"{f}: {e}")

/-- Each alignment as the zero bytes that it takes when the data starts at a multiple of 8. -/
def padded (ro : Array XDir) : Array XDir := Id.run do
  let mut out := #[]
  let mut off := 0
  for d in ro do
    match d with
    | .align a none =>
      let n := (a - off % a) % a
      if n > 0 then out := out.push (.byteArray ⟨Array.replicate n 0⟩)
      off := off + n
    | .word n _ => out := out.push d; off := off + n
    | d => out := out.push d
  return out

def showProgram (q : AProg) : Array String :=
  q.foldl (init := #[".text"]) fun out a =>
    match a with
    | .label l => out.push s!"{l}:"
    | .align a none => if a == gapDir then (out.push ".section .rodata").push "    .balign 8" else out.push s!"    .balign {a}"
    | a => out.push ("    " ++ showDir a)

/-- The checker's text: its code and its read-only data. -/
def readText (files : List String) : IO (XProg × XProg) := do
  -- the first call loads the parser's tables, which may not happen twice at once
  discard <| parseLines #["nop"]
  let tasks ← files.mapM fun f => IO.asTask (readFile f)
  let parts ← tasks.mapM fun t => IO.ofExcept t.get
  return (((parts.map (·.1)).foldl (· ++ ·) #[]).toList, (padded ((parts.map (·.2)).foldl (· ++ ·) #[])).toList)

/-- One line for each directive, for `check_text.sh`. -/
def writeText (out : String) (code ro : XProg) : IO Unit := do
  let h ← IO.FS.Handle.mk out .write
  for (part, p) in [("code", code), ("rodata", ro)] do
    for d in p do h.putStrLn s!"{part}\t{AsmRead.directiveLine d}{AsmRead.extraCol d}"

def whole (out : String) (files : List String) : IO UInt32 := do
  let (code, ro) ← readText files
  let p := (code ++ [Kraken.Directive.align gapDir none] ++ ro).toArray
  let (live, labels) := analyse p {}
  let L : LabelLive := (labels[·]?)
  let missing := (Kraken.X64.Program.usedLabels p.toList).filter (!labels.contains ·)
  unless missing.isEmpty do IO.eprintln s!"labels without a definition: {missing.eraseDups}"; return 1
  let some q := translateText (fun i => (live[i]?).getD .none) L code ro
    | for i in [0:p.size] do
        if (trDir L live[i]! ((live[i + 1]?).getD .none) p[i]!).isNone then
          IO.eprintln s!"not translated: directive {i}, {repr p[i]!}"
      IO.eprintln "not translated"
      return 1
  let h ← IO.FS.Handle.mk out .write
  for l in showProgram q do h.putStrLn l
  IO.println s!"{p.size} directives became {q.length}"
  return 0

def main (args : List String) : IO UInt32 := do
  if let "--whole" :: out :: files := args then return ← whole out files
  if let "--text" :: out :: files := args then
    let (code, ro) ← readText files
    writeText out code ro
    return 0
  let out :: files := args | IO.eprintln "usage: x86arm OUTDIR FILE.s ..."; return 2
  let mut bad := 0
  for f in files do
    let lines := (← IO.FS.lines f).map fun l => ((l.splitOn "#").headD "")
    let items := lines.filterMap fun l => (classify l).map fun i => (i, l)
    let src := items.filterMap fun (i, l) => if i matches .dir then some l else none
    let prog ← parseLines src
    let p := prog.toArray
    let (live, labels) := analyse p {}
    -- a label of another file is taken to have no live flags; build.sh compares the lists of all files
    let L : LabelLive := fun l => some ((labels[l]?).getD .none)
    let h ← IO.FS.Handle.mk (System.FilePath.mk out / (System.FilePath.mk f).fileName.get!) .write
    let mut k := 0
    for (i, l) in items do
      match i with
      | .keep s => h.putStrLn ("    " ++ s)
      | .dir =>
        let d := p[k]!
        let after := (live[k + 1]?).getD .none
        match trDir L live[k]! after d with
        | some c => for a in c do h.putStrLn (if a matches .label _ then showDir a else "    " ++ showDir a)
        | none =>
          bad := bad + 1
          IO.println s!"{(System.FilePath.mk f).fileName.get!}: not translated: {l.trimAscii}   live before {repr live[k]!} after {repr after}"
          h.putStrLn s!"    .error \"not translated: {l.trimAscii}\""
        k := k + 1
    -- for the other files: the labels of this file where a flag is live, and the labels it takes from elsewhere
    let e ← IO.FS.Handle.mk (System.FilePath.mk out / ((System.FilePath.mk f).fileName.get! ++ ".labels")) .write
    for (l, f) in labels.toList do if f != .none then e.putStrLn s!"live {l}"
    for l in (Kraken.X64.Program.usedLabels prog).eraseDups do if !labels.contains l then e.putStrLn s!"uses {l}"
  return if bad == 0 then 0 else 1
