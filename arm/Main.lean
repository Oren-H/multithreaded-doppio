import X86Arm.Bytes.Check
import X86Arm.Process
import X86Arm.Kernel.Write
import Doppio.Start.Text
import AsmRead.Dump
import Kraken.X64.Parser
import Kraken.X64.LabelSet
import Kraken.AArch64.Print

/-!
# `x86arm`: translate the checker's assembly files

    x86arm --whole OUT.s FILE.s ...

takes the files as the checker's text (all code, then the read-only data), runs `translateWhole` on it with the start
code as `Doppio/Start/Text.lean` has it, and writes the result: ONE program with the start code, the system calls and
the checker. That is the program of which `process_arm` speaks. The checker's text is read in the form that the
release's theorem has it in (`AsmRead/Read.lean`); `check_text.sh` compares the two.

    x86arm --check BINARY FILE.s ...

translates the files again and computes whether the linked binary holds that program (`X86Arm/Bytes/Check.lean`).
`--check-changed BINARY N SEED FILE.s ...` tests that computation on `N` binaries with one changed bit.

    x86arm --kernel OUT BINARY TEXT BLOCK MODULES FILE.s ...

writes Lean files into the folder OUT: the same computation in parts, each a theorem for Lean's kernel (`kernel.sh`).

    x86arm --text OUT FILE.s ...

writes the directives of the checker that `--whole` translates, one a line.

The live flags that this program finds are an annotation that `translateWhole` checks. The reading and the printing of
assembly text are outside the theorem.
-/

open X86Arm
open ConLecheX86.Text

def showDir : ADir → String
  -- GNU as reads `adr x30, #12` as an absolute address
  | .instr ⟨.W64, .ADR _ (.int64 12)⟩ => "adr x30, .+12"
  | d => if d == svc then ".inst 0xd4000001" else toString d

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

/-- The program as assembly text. Its three gaps are the changes of section, in this order; `start/link.ld` keeps it. -/
def showProgram (q : AProg) : Array String × List String :=
  q.foldl (init := (#[".globl _arm_start", ".section .start.text,\"ax\""],
      [".section .start.rodata,\"a\"", ".section .checker.text,\"ax\"", ".section .checker.rodata,\"a\""]))
    fun (out, parts) a =>
      match a, parts with
      | .label l, _ => (out.push s!"{l}:", parts)
      | .align a none, _ => if a == gapDir then (out.push (parts.headD ".error \"gap\""), parts.drop 1)
        else (out.push s!"    .balign {a}", parts)
      | a, _ => (out.push ("    " ++ showDir a), parts)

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

/-- The program that the theorem speaks of: `translateWhole` of the release's start code and the text of `files`. -/
def program (files : List String) : IO (Option (Nat × AProg)) := do
  let (code, ro) ← readText files
  let p := (Start.code ++ restText Start.rodata code ro).toArray
  let (live, labels) := analyse p {}
  let L : LabelLive := (labels[·]?)
  let missing := (Kraken.X64.Program.usedLabels p.toList).filter (!labels.contains ·)
  unless missing.isEmpty do IO.eprintln s!"labels without a definition: {missing.eraseDups}"; return none
  let some q := translateWhole (fun i => (live[i]?).getD .none) L Start.code Start.rodata code ro
    | for i in [0:p.size] do
        if (trDir L live[i]! ((live[i + 1]?).getD .none) p[i]!).isNone then
          IO.eprintln s!"not translated: directive {i}, {repr p[i]!}"
      IO.eprintln "not translated"
      return none
  return some (p.size, q)

def whole (out : String) (files : List String) : IO UInt32 := do
  let some (n, q) ← program files | return 1
  let (lines, []) := showProgram q | IO.eprintln "the program has not four parts"; return 1
  let h ← IO.FS.Handle.mk out .write
  for l in lines do h.putStrLn l
  IO.println s!"{n} directives became {q.length}"
  return 0

/-- The bytes of a file as the value that the theorem speaks of: 1024 bytes to a number, 64 numbers to a row. -/
def toFile (b : ByteArray) : Doppio.File :=
  let number (k : Nat) : Nat := Id.run do
    let mut v := 0
    for i in [0:1024] do
      let o := 1024 * k + (1023 - i)
      v := 256 * v + (if o < b.size then (b.get! o).toNat else 0)
    return v
  let n := (b.size + 1023) / 1024
  ⟨b.size, (List.range ((n + 63) / 64)).map fun r => (List.range (min 64 (n - 64 * r))).map fun i => number (64 * r + i)⟩

def hex (n : Nat) : String := "".pushn '0' (64 - (Nat.toDigits 16 n).length) ++ String.ofList (Nat.toDigits 16 n)

/-- Does the binary hold the program? These are the computations that `soundness_of` asks for
(`release/X86ArmRelease/Headline.lean`). The digest is that
of the value that was checked. -/
def checkBinary (binary : String) (files : List String) : IO UInt32 := do
  let some (_, q) ← program files | return 1
  let f := toFile (← IO.FS.readBinFile binary)
  if Bytes.check f q (Bytes.findPlaces f.loaded q) && Bytes.inOrder f.loaded then
    IO.println s!"holds the program of {q.length} directives: {hex f.sha256}"
    return 0
  IO.eprintln s!"{binary} does not hold the program"
  return 1

/-- The files for Lean's kernel. `text` and `block` are the names under which the release's reader declares the checker's
text and the block of tables in it (`pn_data.s`), `modules` the modules that declare them. -/
def kernelFiles (out binary text block modules : String) (files : List String) : IO UInt32 := do
  discard <| parseLines #["nop"]
  let tasks ← files.mapM fun f => IO.asTask (readFile f)
  let parts ← tasks.mapM fun t => IO.ofExcept t.get
  let stems := files.map fun f => ((System.FilePath.mk f).fileStem).getD ""
  let own := ((stems.zip parts).filter (·.1 != "pn_data")).foldl (init := #[]) fun ro (_, p) => ro ++ p.2
  let some (_, _, body) := (stems.zip parts).find? (·.1 == "pn_data") | IO.eprintln "no pn_data.s"; return 1
  let n1 := (padded own).size
  let n2 := (padded (own ++ body.extract 0 1)).size
  let code := (parts.foldl (init := #[]) fun c p => c ++ p.1)
  let ro := padded (own ++ body)
  let p := (Start.code ++ restText Start.rodata code.toList ro.toList).toArray
  let (live, labels) := analyse p {}
  let start := "ConLecheX86.Text.Start"
  let t : Kernel.Texts := {
    startName := start ++ ".code", startRoName := start ++ ".rodata", codeName := text ++ ".code", roName := text ++ ".rodata"
    start := .named (start ++ ".code") (Kernel.list (start ++ ".fn._start") Start.code.toArray)
    startRo := Kernel.list (start ++ ".rodata") Start.rodata.toArray
    code := .named (text ++ ".code") (Kernel.join ((stems.zip parts).toArray.map fun (n, c, _) => Kernel.list s!"{text}.fn.{n}" c))
    ro := .named (text ++ ".rodata") (.app (Kernel.list (text ++ ".rodataOwn") (ro.extract 0 n1))
      (.app (Kernel.list (text ++ ".rodataPad") (ro.extract n1 n2)) (Kernel.list (block ++ ".body") (ro.extract n2 ro.size)))) }
  let f := toFile (← IO.FS.readBinFile binary)
  match Kernel.writeAll (modules.splitOn ",") t (fun i => (live[i]?).getD .none) (labels[·]?) f.loaded f.entry with
  | .error e => IO.eprintln e; return 1
  | .ok fs =>
    for (name, content) in fs do IO.FS.writeFile (System.FilePath.mk out / name) content
    IO.println s!"{fs.size} files for the kernel, {p.size} directives, {labels.size} labels"
    return 0

/-- The check must fail on a binary with one changed bit: `n` times, at a place drawn at random in the loaded parts. -/
def checkChanged (binary : String) (n seed : Nat) (files : List String) : IO UInt32 := do
  let some (_, q) ← program files | return 1
  let b ← IO.FS.readBinFile binary
  let segs := (toFile b).loaded.toArray
  let mut gen := mkStdGen seed
  let mut bits := #[]
  for i in [0:n] do
    let some g := segs[i % segs.size]? | return 1
    let (o, gen') := randNat gen 0 (8 * g.filesz - 1)
    gen := gen'
    bits := bits.push (8 * g.offset + o)
  let mut missed := []
  for o in bits do
    let f := toFile (b.set! (o / 8) (b.get! (o / 8) ^^^ (1 <<< (o % 8)).toUInt8))
    if Bytes.check f q (Bytes.findPlaces f.loaded q) then missed := o :: missed
  IO.println s!"{n} binaries with one changed bit: {n - missed.length} refused"
  for o in missed do IO.eprintln s!"accepted with a change at the byte {o / 8}, bit {o % 8}"
  return if missed.isEmpty then 0 else 1

/-- For `decode_test.py`: what the decoder reads from each word, as assembly text. -/
def decodeAll (file : String) : IO UInt32 := do
  let out ← IO.getStdout
  for l in ← IO.FS.lines file do
    let w := l.toNat!
    out.putStrLn <| match Bytes.decode w with
      | none => "none"
      | some .syscall => "svc #0"
      | some (.instr i) => toString (.instr i : ADir)
  return 0

def main (args : List String) : IO UInt32 := do
  if let "--whole" :: out :: files := args then return ← whole out files
  if let "--check" :: binary :: files := args then return ← checkBinary binary files
  if let "--check-changed" :: binary :: n :: seed :: files := args then
    return ← checkChanged binary n.toNat! seed.toNat! files
  if let "--kernel" :: out :: binary :: text :: block :: modules :: files := args then
    return ← kernelFiles out binary text block modules files
  if let ["--decode", file] := args then return ← decodeAll file
  if let "--text" :: out :: files := args then
    let (code, ro) ← readText files
    writeText out code ro
    return 0
  IO.eprintln "usage: x86arm --whole OUT.s FILE.s ... | x86arm --check BINARY FILE.s ... | x86arm --text OUT FILE.s ..."
  return 2
