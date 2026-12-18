module

public import Std.Data.HashSet

/-!
# The line classifier of the reader (TRUSTED in part) and the lexical rules of the written text (a CHECK)

What is TRUSTED here: `classify`, which decides for every line of a written file whether it is code, a table
entry, a label, a section switch, symbol metadata or nothing (blank or comment). Kraken's parser reads every
code, label and table line (`AsmReader/Read.lean`); this file only says which lines those are, and turns
`.p2align n` of a table section into its zero bytes (the one directive the reader makes itself).

What is only a CHECK (it refuses, it never makes a value): `lexInstr`, the strict grammar of an instruction
line. It narrows the text to one spelling, where GNU `as` and Kraken's parser are
known to read the same thing (for example `$010`: `as` reads octal 8, Kraken's parser decimal 10; both are
refused here).
-/

@[expose] public section

namespace AsmRead

/-- The part of a written file a line belongs to. -/
inductive Part | code | rodata
  deriving Repr, BEq, Inhabited, DecidableEq

/-- What one line of a written file is. -/
inductive Line where
  /-- empty, or only blanks and a comment -/
  | blank
  /-- `.text`: the code part begins -/
  | text
  /-- `.section .rodata`: the table part begins -/
  | rodata
  /-- `.globl N`, `.type N, @function`, `.type N, @object`, `.size N, .-N`: symbol metadata, no bytes -/
  | meta_ (what : String)
  /-- `N:` alone on its line -/
  | label (name : String)
  /-- an instruction (comment removed, blanks trimmed) -/
  | instr (code : String)
  /-- `.byte v`, `.short v`, `.long v`, `.quad v` -/
  | data (bytes : Nat) (value : Int) (code : String)
  /-- `.p2align n` (tables only) -/
  | p2align (n : Nat)
  deriving Repr, BEq, Inhabited

def isNameStart (c : Char) : Bool := c.isAlpha || c == '_'
def isNameChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-- `[A-Za-z_][A-Za-z0-9_]*` -/
def isName (s : List Char) : Bool :=
  match s with
  | c :: cs => isNameStart c && cs.all isNameChar
  | [] => false

def isBlank (c : Char) : Bool := c == ' ' || c == '\t'

def trimL (s : List Char) : List Char := s.dropWhile isBlank
def trimR (s : List Char) : List Char := (s.reverse.dropWhile isBlank).reverse
def trim (s : List Char) : List Char := trimR (trimL s)

/-- The line without its comment: everything before the first `#`. -/
def stripComment (s : List Char) : List Char := s.takeWhile (· != '#')

def digitVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def digitsVal (base : Nat) (ds : List Char) : Option Nat :=
  ds.foldlM (fun acc c => do
    let d ← digitVal c
    if d < base then some (acc * base + d) else none) 0

/-- An integer of the written text: `-`? then `0`, or `[1-9][0-9]*`, or `0x[0-9a-f]+`. Nothing else
(no leading zero: `as` reads `010` as octal; no `0b`, `0o`, `_`, `+`, character literals). -/
def parseInt (s : List Char) : Option Int := do
  let (neg, ds) := match s with
    | '-' :: r => (true, r)
    | r => (false, r)
  let v ← match ds with
    | ['0'] => some 0
    | '0' :: 'x' :: hs =>
      if hs.isEmpty || !hs.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) then none else digitsVal 16 hs
    | c :: cs => if '1' ≤ c && c ≤ '9' && cs.all Char.isDigit then digitsVal 10 (c :: cs) else none
    | [] => none
  return if neg then -(v : Int) else v

def reg64 : List String :=
  ["rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rsp", "rbp",
   "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]
def reg32 : List String :=
  ["eax", "ebx", "ecx", "edx", "esi", "edi", "esp", "ebp",
   "r8d", "r9d", "r10d", "r11d", "r12d", "r13d", "r14d", "r15d"]
def reg16 : List String :=
  ["ax", "bx", "cx", "dx", "si", "di", "sp", "bp",
   "r8w", "r9w", "r10w", "r11w", "r12w", "r13w", "r14w", "r15w"]
def reg8 : List String :=
  ["al", "bl", "cl", "dl", "sil", "dil", "spl", "bpl",
   "r8b", "r9b", "r10b", "r11b", "r12b", "r13b", "r14b", "r15b"]

/-- The width in bits of a general-purpose register name of the written text (no `ah`..`dh`). -/
def regBits (r : String) : Option Nat :=
  if reg64.contains r then some 64 else if reg32.contains r then some 32
  else if reg16.contains r then some 16 else if reg8.contains r then some 8 else none

/-- An operand of an instruction line, as the written text spells it. -/
inductive Opd where
  | reg (name : String) (bits : Nat)
  | imm (value : Int)
  /-- `d(%b)`, `(%b,%i)`, `d(,%i,s)`, ...: displacement, base, index, scale -/
  | mem (disp : Int) (base : Option String) (index : Option String) (scale : Nat)
  /-- `<table>(%rip)` -/
  | rip (label : String)
  /-- a branch or call target -/
  | target (label : String)
  deriving Repr, BEq, Inhabited

/-- The vector registers of the written text: `%xmm0`..`%xmm15` (128 bits), `%ymm0`..`%ymm15` (256 bits). -/
def vecBits (r : String) : Option Nat :=
  let ok (p : String) := r.startsWith p && (match (r.drop p.length).toString.toNat? with
    | some k => k < 16 && (r.drop p.length).toString == toString k | none => false)
  if ok "xmm" then some 128 else if ok "ymm" then some 256 else none

/-- `%name` with a register of the written text (general-purpose: 8 to 64 bits; vector: 128, 256). -/
def lexReg (s : List Char) : Except String (String × Nat) :=
  match s with
  | '%' :: r =>
    let n := String.ofList r
    match regBits n, vecBits n with
    | some b, _ => .ok (n, b)
    | none, some b => .ok (n, b)
    | none, none => .error s!"unknown register '%{n}'"
  | _ => .error s!"expected a register, got '{String.ofList s}'"

def lexReg64 (s : List Char) : Except String String := do
  let (n, b) ← lexReg s
  unless b == 64 && regBits n == some 64 do throw s!"address register '%{n}' is not a 64-bit register"
  return n

/-- Split at the commas that are not inside parentheses. -/
def splitTop (s : List Char) : List (List Char) := Id.run do
  let mut out : Array (List Char) := #[]
  let mut cur : Array Char := #[]
  let mut depth : Nat := 0
  for c in s do
    if c == ',' && depth == 0 then
      out := out.push cur.toList
      cur := #[]
    else
      if c == '(' then depth := depth + 1
      if c == ')' then depth := depth - 1
      cur := cur.push c
  out := out.push cur.toList
  return out.toList

/-- One operand (already trimmed; no blank may stand inside it). -/
def lexOperand (s : List Char) : Except String Opd := do
  if s.any isBlank then throw s!"blank inside the operand '{String.ofList s}'"
  match s with
  | '%' :: _ => let (n, b) ← lexReg s; return .reg n b
  | '$' :: r =>
    match parseInt r with
    | some v => return .imm v
    | none => throw s!"bad immediate '{String.ofList s}' (decimal without a leading zero, or 0x hex)"
  | _ =>
    match s.splitOn '(' with
    | [pre] =>
      if isName pre then return .target (String.ofList pre)
      else throw s!"bad operand '{String.ofList s}'"
    | [pre, rest] =>
      unless rest.getLast? == some ')' do throw s!"bad memory operand '{String.ofList s}'"
      let inner := rest.dropLast
      if inner == "%rip".toList then
        if isName pre then return .rip (String.ofList pre)
        else throw s!"only '<table>(%rip)' is allowed with %rip, got '{String.ofList s}'"
      let disp ← if pre.isEmpty then pure 0 else
        match parseInt pre with
        | some v => pure v
        | none => throw s!"bad displacement '{String.ofList pre}' in '{String.ofList s}'"
      match splitTop inner with
      | [b] => return .mem disp (some (← lexReg64 b)) none 1
      | [b, i] =>
        if b.isEmpty then throw s!"an index without a base needs a scale: '{String.ofList s}'"
        return .mem disp (some (← lexReg64 b)) (some (← lexReg64 i)) 1
      | [b, i, sc] =>
        let scale ← match String.ofList sc with
          | "2" => pure 2 | "4" => pure 4 | "8" => pure 8
          | x => throw s!"scale '{x}' (write 2, 4 or 8; scale 1 is written by leaving it out)"
        let idx ← lexReg64 i
        if idx == "rsp" then throw "%rsp cannot be an index register"
        if b.isEmpty then return .mem disp none (some idx) scale
        return .mem disp (some (← lexReg64 b)) (some idx) scale
      | _ => throw s!"bad memory operand '{String.ofList s}'"
    | _ => throw s!"bad operand '{String.ofList s}'"

/-- An instruction line of the written text: an optional prefix (`rep`, `lock`), the mnemonic
(`[a-z][a-z0-9]*`), then operands separated by commas. -/
structure Lexed where
  pfx : Option String
  mnemonic : String
  operands : List Opd
  deriving Repr, BEq, Inhabited

def isMnemonic (s : List Char) : Bool :=
  match s with
  | c :: cs => ('a' ≤ c && c ≤ 'z') && cs.all (fun c => ('a' ≤ c && c ≤ 'z') || c.isDigit)
  | [] => false

def lexInstr (code : List Char) : Except String Lexed := do
  let (w1, rest) := (code.takeWhile (!isBlank ·), trimL (code.dropWhile (!isBlank ·)))
  let (pfx, mn, rest) ←
    if w1 == "rep".toList || w1 == "lock".toList then
      let w2 := rest.takeWhile (!isBlank ·)
      pure (some (String.ofList w1), w2, trimL (rest.dropWhile (!isBlank ·)))
    else pure (none, w1, rest)
  unless isMnemonic mn do throw s!"bad mnemonic '{String.ofList mn}' (lower case letters and digits)"
  if rest.contains ';' then throw "';' is not allowed (one instruction per line)"
  let ops ← if rest.isEmpty then pure [] else (splitTop rest).mapM (fun o => lexOperand (trim o))
  let n := String.ofList mn
  -- a bare name is a branch or call target only
  for o in ops do
    if let .target _ := o then
      unless (n.startsWith "j" || n == "callq") && ops.length == 1 do
        throw s!"a label operand stands only as the target of a jump or 'callq'"
  if n == "nop" && !ops.isEmpty then throw "only a plain 'nop' is allowed"
  return { pfx, mnemonic := n, operands := ops }

/-- The value range of a data word of `k` bytes, as either a signed or an unsigned number. -/
def dataRange (k : Nat) (v : Int) : Bool := -(2 ^ (8 * k - 1) : Int) ≤ v && v < (2 ^ (8 * k) : Int)

def dataBytes (dir : String) : Option Nat :=
  match dir with
  | ".byte" => some 1 | ".short" => some 2 | ".long" => some 4 | ".quad" => some 8 | _ => none

/-- Classify one line. `inRodata`: the file's table part has begun. Errors name what is wrong. -/
def classify (inRodata : Bool) (raw : String) : Except String Line := do
  let cs := raw.toList
  if cs.any (fun c => c.toNat > 127 || c == '\r' || (c.toNat < 32 && c != '\t')) then
    throw "only printable ASCII, blanks and tabs (no CR, no other control character)"
  -- A tab is a blank like a space for `as`; Lean's tokenizer, which Kraken's parser uses, refuses tabs, so
  -- every tab is given to it as a space (the only change the reader makes to a line's characters).
  let s := (trim (stripComment cs)).map (fun c => if c == '\t' then ' ' else c)
  if s.isEmpty then return .blank
  let str := String.ofList s
  -- a label alone on its line
  if s.getLast? == some ':' then
    let n := s.dropLast
    if isName n then return .label (String.ofList n)
    throw s!"bad label '{str}' (a name [A-Za-z_][A-Za-z0-9_]* followed by ':', alone on its line)"
  if s.contains ':' then throw s!"a label stands alone on its line: '{str}'"
  match s with
  | '.' :: _ =>
    let w := s.takeWhile (!isBlank ·)
    let arg := trimL (s.dropWhile (!isBlank ·))
    match String.ofList w with
    | ".text" =>
      unless arg.isEmpty do throw s!"'.text' takes nothing: '{str}'"
      return .text
    | ".section" =>
      unless arg == ".rodata".toList do throw s!"only '.section .rodata' is allowed: '{str}'"
      return .rodata
    | ".globl" =>
      unless isName arg do throw s!"bad '.globl': '{str}'"
      return .meta_ str
    | ".type" =>
      match (splitTop arg).map trim with
      | [n, k] =>
        unless isName n && (k == "@function".toList || k == "@object".toList) do
          throw s!"bad '.type': '{str}'"
        return .meta_ str
      | _ => throw s!"bad '.type': '{str}'"
    | ".size" =>
      match (splitTop arg).map trim with
      | [n, e] =>
        unless isName n && e == ['.', '-'] ++ n do throw s!"only '.size N, .-N' is allowed: '{str}'"
        return .meta_ str
      | _ => throw s!"bad '.size': '{str}'"
    | ".p2align" =>
      unless inRodata do throw "'.p2align' only in the table part ('.section .rodata'); no alignment in code"
      match digitsVal 10 arg with
      | some n => if n ≤ 6 && arg.length == 1 then return .p2align n else throw s!"'.p2align n' with n in 0..6: '{str}'"
      | none => throw s!"bad '.p2align': '{str}'"
    | d =>
      match dataBytes d with
      | some k =>
        unless inRodata do throw s!"'{d}' only in the table part ('.section .rodata')"
        match parseInt arg with
        | some v =>
          unless dataRange k v do throw s!"value {v} does not fit '{d}' ({k} bytes)"
          return .data k v str
        | none => throw s!"'{d}' takes ONE integer (decimal without a leading zero, or 0x hex): '{str}'"
      | none => throw s!"directive '{d}' is not allowed"
  | _ =>
    if inRodata then throw s!"an instruction in the table part: '{str}'"
    let _ ← lexInstr s
    return .instr str

/-- The operand kinds of the allowed list (`Leap/AsmReader/allowed-instructions.tsv`): every way this operand may be
written there (a memory operand's width is the instruction's, so every width is tried; `%cl` is `cl` or `r8`). -/
def kinds (mn : String) (o : Opd) : List String :=
  match o with
  | .reg n b =>
    if b == 128 then ["xmm"] else if b == 256 then ["ymm"]
    else if n == "cl" then ["cl", "r8"] else [s!"r{b}"]
  | .imm _ => if mn == "movabsq" then ["imm64"] else ["imm"]
  | .mem .. | .rip _ => ["m8", "m16", "m32", "m64", "m128", "m256"]
  | .target _ => ["label"]

/-- Every key `(mnemonic, operand kinds)` under which the line may stand in the allowed list. -/
def formKeys (lx : Lexed) : List String :=
  let mn := match lx.pfx with | some p => p ++ " " ++ lx.mnemonic | none => lx.mnemonic
  let combos : List (List String) :=
    lx.operands.foldr (fun o acc => (kinds lx.mnemonic o).flatMap (fun k => acc.map (k :: ·))) [[]]
  combos.map fun ks => mn ++ "\t" ++ (if ks.isEmpty then "-" else ",".intercalate ks)

/-- The allowed forms of a table in the allowed list's format: rows `mnemonic \t operands \t state ...`. -/
def allowedForms (tsv : String) : Std.HashSet String := Id.run do
  let mut out : Std.HashSet String := {}
  for l in tsv.splitOn "\n" do
    match l.splitOn "\t" with
    | mn :: ops :: st :: _ => if st == "allowed" then out := out.insert (mn ++ "\t" ++ ops)
    | _ => pure ()
  return out

end AsmRead
