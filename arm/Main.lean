import X86Arm.Translate
import Kraken.X64.Parser
import Kraken.X64.LabelSet
import Kraken.AArch64.Print

/-!
# `x86arm`: translate the checker's assembly files

    x86arm OUTDIR FILE.s ...

writes `OUTDIR/FILE.s` in AArch64 assembly for each file and `OUTDIR/FILE.s.labels` (below), and lists the instructions that it cannot translate. Nothing
here is trusted by the theorem: the live flags that this program finds are an annotation that `translate` checks, and
an instruction that `translate` refuses is reported and not written.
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

def isData (l : String) : Bool := [".quad", ".long", ".short", ".byte"].any (l.startsWith ·)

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

def main (args : List String) : IO UInt32 := do
  let out :: files := args | IO.eprintln "usage: x86arm OUTDIR FILE.s ..."; return 2
  let mut bad := 0
  for f in files do
    let lines := (← IO.FS.lines f).map fun l => ((l.splitOn "#").headD "")
    let items := lines.filterMap fun l => (classify l).map fun i => (i, l)
    let src := items.filterMap fun (i, l) => if i matches .dir then some l else none
    let mut prog : List XDir := []
    if src.all (fun l => l.trimAscii.toString.endsWith ":") then
      prog := src.toList.map fun l => .label (l.trimAscii.toString.dropEnd 1).toString
    else
      -- in parts: the parser's recursion is as deep as its text is long
      for k in [0:src.size / 1000 + 1] do
        let part := src.extract (1000 * k) (1000 * (k + 1))
        if part.size != 0 then
          prog := prog ++ (← Kraken.X64.Parser.parse ("\n".intercalate part.toList))
    if prog.length != src.size then
      throw (.userError s!"{f}: {src.size} lines and {prog.length} directives")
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
