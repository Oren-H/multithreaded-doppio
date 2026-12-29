import X86Arm.Micro
import Kraken.X64.Semantics

/-!
# The translator

One x86-64 directive becomes a list of AArch64 directives. An instruction form that is not in the list below makes the
translator answer `none`: it never guesses.

* **Registers.** `gpr` gives each x86-64 register its own X register. `rsp` is a general register, not `SP`: the
  processor checks the alignment of `SP`. `X16`, `X17` and `X19` to `X21` are scratch.
* **Flags.** Where a flag is live, `N = sf`, `Z = zf`, `V = of` and `C = not cf`: a compare gives exactly this. Which
  flags are live where is an annotation of the program (`Live`), found by code that is not trusted and checked here.
-/

namespace X86Arm

open Kraken.AArch64 (XReg XRegOrXzr RegWidth MemWidth)
open Kraken.X64 (Reg64 Reg Width AddrExpr RegOrMem Operand ShiftCountExpr)

abbrev XDir := Kraken.X64.Directive
abbrev XOp := Kraken.X64.Operation

/-! ## Registers -/

/-- The X register that holds an x86-64 register. -/
def gpr : Reg64 → XReg
  | .rax => .X0 | .rcx => .X1 | .rdx => .X2 | .rbx => .X3
  | .rsp => .X4 | .rbp => .X5 | .rsi => .X6 | .rdi => .X7
  | .r8 => .X8 | .r9 => .X9 | .r10 => .X10 | .r11 => .X11
  | .r12 => .X12 | .r13 => .X13 | .r14 => .X14 | .r15 => .X15

/-- Scratch: an address. -/
abbrev TA : XReg := .X16
/-- Scratch: the source operand. -/
abbrev TS : XReg := .X17
/-- Scratch: the destination operand and the result. -/
abbrev TD : XReg := .X19
abbrev T1 : XReg := .X20
abbrev T2 : XReg := .X21

/-! ## Flags -/

/-- The flags that are live at a place. -/
structure Live where
  cf : Bool := false
  zf : Bool := false
  sf : Bool := false
  of : Bool := false
  deriving DecidableEq, Repr, Inhabited

def Live.none : Live := {}
def Live.sub (a b : Live) : Bool := (!a.cf || b.cf) && (!a.zf || b.zf) && (!a.sf || b.sf) && (!a.of || b.of)
def Live.union (a b : Live) : Live := ⟨a.cf || b.cf, a.zf || b.zf, a.sf || b.sf, a.of || b.of⟩

/-- The flags a condition reads, and the AArch64 condition with the same value. The parity flag has none. -/
def cond : Kraken.X64.CondCode → Option (Live × Kraken.AArch64.CondCode)
  | .o => some ({ of := true }, .VS) | .no => some ({ of := true }, .VC)
  | .c => some ({ cf := true }, .CC) | .nc => some ({ cf := true }, .CS)
  | .z => some ({ zf := true }, .EQ) | .nz => some ({ zf := true }, .NE)
  | .be => some ({ cf := true, zf := true }, .LS) | .a => some ({ cf := true, zf := true }, .HI)
  | .s => some ({ sf := true }, .MI) | .ns => some ({ sf := true }, .PL)
  | .l => some ({ sf := true, of := true }, .LT) | .ge => some ({ sf := true, of := true }, .GE)
  | .le => some ({ sf := true, of := true, zf := true }, .LE)
  | .g => some ({ sf := true, of := true, zf := true }, .GT)
  | .p | .np => none

/-! ## Constants and addresses -/

def chunk (v : BitVec 64) (k : Fin 4) : BitVec 16 := v.extractLsb' (16 * k.val) 16

/-- `d := v`. -/
def loadImm (d : XReg) (v : BitVec 64) : List M :=
  if chunk v 3 = 0xffff#16 then
    M.movn d (~~~chunk v 0) 0 ::
      ([1, 2, 3].filterMap fun k => if chunk v k = 0xffff#16 then none else some (M.movk d (chunk v k) k))
  else
    M.movz d (chunk v 0) 0 ::
      ([1, 2, 3].filterMap fun k => if chunk v k = 0#16 then none else some (M.movk d (chunk v k) k))

/-- `d := n + v`; `T2` is used when `v` is large. -/
def addConst (d n : XReg) (v : BitVec 64) : List M :=
  if v = 0 then [.alu .orr .W64 d .XZR (.reg n)]
  else if v.toNat < 4096 then [.addi d n (v.setWidth 12) false]
  else if (-v).toNat < 4096 then [.subi d n ((-v).setWidth 12) false]
  else if v.toNat < 2 ^ 24 then [.addi d n ((v >>> 12).setWidth 12) true, .addi d d (v.setWidth 12) false]
  else loadImm T2 v ++ [.alu .add .W64 d (.reg n) (.reg T2)]

def scaleOf : Width → Fin 4
  | .W8 => 0 | .W16 => 1 | .W32 => 2 | .W64 => 3

/-- An address as a register and a constant; the code may write `t`. `lab` says which labels may be used as an
address. -/
def addrBase (lab : String → Bool) (t : XReg) (a : AddrExpr) : Option (List M × XReg × BitVec 64) :=
  match a with
  | ⟨some (.reg b), none, .int64 d⟩ => some ([], gpr b, d.toBitVec)
  | ⟨some (.reg b), some ⟨i, c⟩, .int64 d⟩ => some ([.addlsl t (.reg (gpr b)) (.reg (gpr i)) (scaleOf c)], t, d.toBitVec)
  | ⟨none, some ⟨i, c⟩, .int64 d⟩ => some ([.addlsl t .XZR (.reg (gpr i)) (scaleOf c)], t, d.toBitVec)
  | ⟨some .rip, none, .sub (.label l) .after_current_instruction⟩ =>
    if lab l then some ([.adrp t l, .addlo t t l], t, 0) else none
  | _ => none

/-- `t := ` the address. -/
def addrReg (lab : String → Bool) (t : XReg) (a : AddrExpr) : Option (List M) :=
  match addrBase lab t a with
  | some (c, b, d) => some (c ++ addConst t b d)
  | none => none

def memW : Width → MemWidth
  | .W8 => .W8 | .W16 => .W16 | .W32 => .W32 | .W64 => .W64

/-- The offset `d` as a field of the instruction, if it has one. -/
def offset (w : Width) (d : BitVec 64) : Option Off :=
  let i := d.toNat / w.bytes
  if i < 4096 ∧ i * w.bytes = d.toNat then some (.scaled (BitVec.ofNat 12 i))
  else if -256 ≤ d.toInt ∧ d.toInt < 256 then some (.unscaled (d.setWidth 9))
  else none

/-- An address for a load or a store of the width `w`. -/
def addrMem (lab : String → Bool) (w : Width) (a : AddrExpr) : Option (List M × XReg × Off) :=
  match addrBase lab TA a with
  | some (c, b, d) =>
    match offset w d with
    | some o => some (c, b, o)
    | none => some (c ++ addConst TA b d, TA, .scaled 0)
  | none => none

/-! ## Operands -/

/-- The width of the registers that an operation of the width `w` uses. -/
def rw : Width → RegWidth
  | .W64 => .W64 | _ => .W32

def isWide : Width → Bool
  | .W32 | .W64 => true | _ => false

/-- Where a register or memory operand is after the code: its register, and for a memory operand its address. The low
bits of the register are the operand; the other bits are open. -/
structure Loc where
  code : List M
  reg : XReg
  mem : Option (XReg × Off)

def fetch (lab : String → Bool) (t : XReg) {w : Width} : RegOrMem w → Option Loc
  | .reg (.low r _) => some ⟨[], gpr r, none⟩
  | .reg _ => none
  | .mem a =>
    match addrMem lab w a with
    | some (c, b, o) => some ⟨c ++ [.ld (memW w) t b o], t, some (b, o)⟩
    | none => none

/-- A source operand: the code and the register. -/
def fetchSrc (lab : String → Bool) {w : Width} : Operand w → Option (List M × XRegOrXzr)
  | .regOrMem o => (fetch lab TS o).map fun l => (l.code, .reg l.reg)
  | .imm (.int64 v) => if v = 0 then some ([], .XZR) else some (loadImm TS v.toBitVec, .reg TS)
  | .imm _ => none

/-- Where the result of an operation goes: into the register itself for 32 and 64 bits, else into scratch. -/
def resReg {w : Width} : RegOrMem w → XReg
  | .reg (.low r _) => if isWide w then gpr r else TD
  | _ => TD

/-- From `resReg` to the destination; `m` is the address that `fetch` found. -/
def writeBack {w : Width} (d : RegOrMem w) (m : Option (XReg × Off)) : Option (List M) :=
  match d, m with
  | .reg (.low r _), _ =>
    match w with
    | .W8 => some [.bfi (gpr r) (.reg TD) false]
    | .W16 => some [.bfi (gpr r) (.reg TD) true]
    | _ => some []
  | .mem _, some (b, o) => some [.st (memW w) (.reg TD) b o]
  | _, _ => none

/-! ## Flags after an operation -/

/-- `8`- and `16`-bit values move to the top of 32 bits, where a 32-bit operation gives their flags. -/
def up : Width → Fin 32
  | .W8 => 24 | .W16 => 16 | _ => 0

/-- The flags of a result, with `cf = of = false`: a comparison with 0. -/
def flagsOf (w : Width) (r : XReg) : List M :=
  if isWide w then [.subsi (rw w) .XZR r 0] else [.lsli .W32 T1 (.reg r) (up w), .subsi .W32 .XZR T1 0]

/-- After an addition `C` is the carry; `cf` needs its negation. Only `cf` is right after this. -/
def flipC : List M := [.csetn T1 .CS, .subsi .W64 .XZR T1 1]

/-- What `flipC` can do: `cf` alone. -/
def Live.addOk (l : Live) : Bool := !l.cf || (!l.zf && !l.sf && !l.of)

/-! ## The operations -/

inductive Bin | add | sub | and | or | xor
  deriving DecidableEq, Repr

def Bin.alu : Bin → Alu
  | .add => .add | .sub => .sub | .and => .and | .or => .orr | .xor => .eor

/-- `d := b op a` with the flags that are live. `d` may be `a` or `b`. -/
def binCode (op : Bin) (w : Width) (live : Live) (d : XReg) (b a : XRegOrXzr) : Option (List M) :=
  match op with
  | .add =>
    if !live.addOk then none else
    let flip := if live.cf then flipC else []
    if isWide w then some (.adds (rw w) (.reg d) b a :: flip)
    else if live = .none then some [.alu .add .W32 d b a]
    else some (.lsli .W32 T1 b (up w) :: .lsli .W32 T2 a (up w) :: .adds .W32 .XZR (.reg T1) (.reg T2) ::
      (flip ++ [.alu .add .W32 d b a]))
  | .sub =>
    if isWide w then some [.subs (rw w) (.reg d) b a]
    else if live = .none then some [.alu .sub .W32 d b a]
    else some [.lsli .W32 T1 b (up w), .lsli .W32 T2 a (up w), .subs .W32 .XZR (.reg T1) (.reg T2),
      .alu .sub .W32 d b a]
  | op =>
    if live = .none then some [.alu op.alu (rw w) d b a]
    else some (.alu op.alu (rw w) d b a :: flagsOf w d)

def binary (lab : String → Bool) (op : Bin) {w : Width} (live : Live) (d : RegOrMem w) (s : Operand w) :
    Option (List M) := do
  let l ← fetch lab TD d
  let (c, a) ← fetchSrc lab s
  let k ← binCode op w live (resReg d) (.reg l.reg) a
  let e ← writeBack d l.mem
  some (c ++ l.code ++ k ++ e)

def cmpCode (w : Width) (a b : XRegOrXzr) : List M :=
  if isWide w then [.subs (rw w) .XZR a b]
  else [.lsli .W32 T1 a (up w), .lsli .W32 T2 b (up w), .subs .W32 .XZR (.reg T1) (.reg T2)]

def testCode (w : Width) (live : Live) (a b : XRegOrXzr) : List M :=
  if isWide w && !live.cf then [.ands (rw w) .XZR a b]
  else .alu .and (rw w) TD a b :: flagsOf w TD

/-- An operation with one operand. -/
def unary (lab : String → Bool) {w : Width} (d : RegOrMem w) (k : XReg → XRegOrXzr → Option (List M)) :
    Option (List M) := do
  let l ← fetch lab TD d
  let c ← k (resReg d) (.reg l.reg)
  let e ← writeBack d l.mem
  some (l.code ++ c ++ e)

inductive Sh | shl | shr | sar
  deriving DecidableEq, Repr

def Sh.imm (op : Sh) (w : RegWidth) (d : XReg) (a : XRegOrXzr) (k : Fin w.bits) : M :=
  match op with | .shl => .lsli w d a k | .shr => .lsri w d a k | .sar => .asri w d a k

/-- A shift of a 32- or 64-bit value by a constant that is not 0, or by `cl` where no flag is live. -/
def shiftCode (op : Sh) (w : Width) (live : Live) (c : ShiftCountExpr) (d : XReg) (a : XRegOrXzr) : Option (List M) :=
  if !isWide w || live.cf || live.of then none else
  match c with
  | .cl =>
    if live ≠ .none then none else
    some [.alu (match op with | .shl => .lslv | .shr => .lsrv | .sar => .asrv) (rw w) d a (.reg (gpr .rcx))]
  | .imm8 (.int64 v) =>
    let n := v.toBitVec.toNat
    if h : 0 < n ∧ n < (rw w).bits then
      some (op.imm (rw w) d a ⟨n, h.2⟩ :: if live = .none then [] else flagsOf w d)
    else none
  | _ => none

/-- `x := a + 1` or `a - 1` for 64 bits, where `cf` stays as it was and is live after. For the other flags `x` is added
to `-C` and `C`: that gives `x` again, and `C` as the carry. -/
def stepKeepC (op : Alu) (live : Live) (x : XReg) (a : XRegOrXzr) : Option (List M) :=
  if live.of then none else
  some ([.movz T1 1 0, .alu op .W64 x a (.reg T1)] ++
    if live.zf || live.sf then [.csetn T1 .CS, .subi T1 T1 1 false, .adcs .W64 .XZR (.reg x) (.reg T1)] else [])

/-- One bit of a long division of `TD:TS` by `b`, where `TD < b`: the next bit of the quotient comes into `TS`. -/
def divStep (b : XRegOrXzr) : List M :=
  [.adds .W64 (.reg TS) (.reg TS) (.reg TS), .adcs .W64 (.reg TD) (.reg TD) (.reg TD), .csetn T1 .CC,
    .subs .W64 (.reg T2) (.reg TD) b, .sbcs .W64 .XZR (.reg T1) .XZR,
    .csel .W64 TD (.reg T2) (.reg TD) .CS, .adcs .W64 (.reg TS) (.reg TS) .XZR]

def divSteps (b : XRegOrXzr) : Nat → List M
  | 0 => []
  | n + 1 => divStep b ++ divSteps b n

/-- The division of `rdx:rax`. AArch64 has none of a value of 128 bits by one of 64, so that one goes bit by bit. -/
def divCode (w : Width) (b : XRegOrXzr) : Option (List M) :=
  let ax := XRegOrXzr.reg (gpr .rax)
  let dx := XRegOrXzr.reg (gpr .rdx)
  match w with
  | .W64 => some ([.alu .orr .W64 TS .XZR ax, .alu .orr .W64 TD .XZR dx] ++ divSteps b 64 ++
      [.alu .orr .W64 (gpr .rax) .XZR (.reg TS), .alu .orr .W64 (gpr .rdx) .XZR (.reg TD)])
  | .W32 => some [.lsli .W64 TS dx 32, .alu .orr .W32 TD .XZR ax, .alu .orr .W64 TS (.reg TS) (.reg TD),
      .alu .orr .W32 TD .XZR b, .alu .udiv .W64 T1 (.reg TS) (.reg TD),
      .msub .W32 (gpr .rdx) (.reg T1) (.reg TD) (.reg TS), .alu .orr .W32 (gpr .rax) .XZR (.reg T1)]
  | _ => none

/-- A move to a register. -/
def movReg (lab : String → Bool) {w : Width} (r : Reg w) (s : Operand w) : Option (List M) :=
  match r, s with
  | .low r _, .imm (.int64 v) =>
    if isWide w then some (loadImm (gpr r) ((v.toBitVec.setWidth w.bits).setWidth 64)) else movAny r s
  | .low r _, s => movAny r s
  | _, _ => none
where
  movAny (r : Reg64) (s : Operand w) : Option (List M) := do
    let (c, a) ← fetchSrc lab s
    let e ← writeBack (.reg (.low r w)) none
    some (c ++ [.alu .orr (rw w) (resReg (.reg (.low r w))) .XZR a] ++ e)

/-- An operation with no effect on memory or control flow, other than a load and a store of its operands. `f` holds the
flags that are live before it, `live` those that are live after it. -/
def trOp (lab : String → Bool) (f live : Live) {w : Width} : XOp w → Option (List M)
  -- moves: no flag changes
  | .mov (.reg r) s => keep (movReg lab r s)
  | .mov (.mem d) s => keep do
    let (c, a) ← fetchSrc lab s
    let (e, b, o) ← addrMem lab w d
    match s with
    | .regOrMem (.mem _) => none
    | _ => some (c ++ e ++ [.st (memW w) a b o])
  | .movzx (w' := w') (.reg (.low r _)) s => keep do
    let l ← fetch lab TS s
    if !isWide w then none else
    match w' with
    | .W8 => some (l.code ++ [.uxt (gpr r) (.reg l.reg) false])
    | .W16 => some (l.code ++ [.uxt (gpr r) (.reg l.reg) true])
    | _ => none
  | .movsx (w' := w') (.reg (.low r _)) s => keep do
    let l ← fetch lab TS s
    match w, w' with
    | .W64, .W32 => some (l.code ++ [.sxtw (gpr r) (.reg l.reg)])
    | _, _ => none
  | .lea (.low r _) a => keep do
    match w with
    | .W64 => addrReg lab (gpr r) a
    | .W32 => some ((← addrReg lab TA a) ++ [.alu .orr .W32 (gpr r) .XZR (.reg TA)])
    | _ => none
  | .push s => keep do
    let (c, a) ← fetchSrc lab s
    match w with
    | .W64 =>
      if a = .reg (gpr .rsp) then none else some (c ++ [.push a (gpr .rsp)])
    | _ => none
  | .pop (.reg (.low r _)) => keep <|
    match w with
    | .W64 => if r = .rsp then none else some [.pop (gpr r) (gpr .rsp)]
    | _ => none
  | .xchg (.reg (.low r _)) (.low q _) => keep <|
    match w with
    | .W64 => some [.alu .orr .W64 TD .XZR (.reg (gpr r)), .alu .orr .W64 (gpr r) .XZR (.reg (gpr q)),
        .alu .orr .W64 (gpr q) .XZR (.reg TD)]
    | _ => none
  | .bswap (.low r _) => keep (if isWide w then some [.rev (rw w) (gpr r) (.reg (gpr r))] else none)
  | .not d => keep (unary lab d fun x a => some (loadImm T1 (-1) ++ [.alu .eor (rw w) x a (.reg T1)]))
  | .setcc cc d => do
    let (u, c) ← cond cc
    if u.sub f && live.sub f then
      match w, d with
      | .W8, .reg (.low r _) => some [.csetn TD c.invert, .bfi (gpr r) (.reg TD) false]
      | _, _ => none
    else none
  | .cmovcc cc (.low r _) s => do
    let (u, c) ← cond cc
    if u.sub f && live.sub f && isWide w then
      let l ← fetch lab TS s
      some (l.code ++ [.csel (rw w) (gpr r) (.reg l.reg) (.reg (gpr r)) c])
    else none
  | .nop => keep (some [.nop])
  | .prefetch _ _ => keep (some [.nop])
  -- arithmetic
  | .add d s => binary lab .add live d s
  | .sub d s => binary lab .sub live d s
  | .and d s => binary lab .and live d s
  | .or d s => binary lab .or live d s
  | .xor d s => binary lab .xor live d s
  | .cmp a b => do
    let l ← fetch lab TD a
    let (c, r) ← fetchSrc lab b
    some (c ++ l.code ++ cmpCode w (.reg l.reg) r)
  | .test a b => do
    let l ← fetch lab TD a
    let (c, r) ← fetchSrc lab b
    some (c ++ l.code ++ testCode w live (.reg l.reg) r)
  | .adc d s => do
    if !f.cf || !isWide w || !live.addOk then none else
    let l ← fetch lab TD d
    let (c, a) ← fetchSrc lab s
    let e ← writeBack d l.mem
    some (c ++ l.code ++ flipC ++ [.adcs (rw w) (.reg (resReg d)) (.reg l.reg) a] ++
      (if live.cf then flipC else []) ++ e)
  | .sbb d s => do
    if !f.cf || !isWide w then none else
    let l ← fetch lab TD d
    let (c, a) ← fetchSrc lab s
    let e ← writeBack d l.mem
    some (c ++ l.code ++ [.sbcs (rw w) (.reg (resReg d)) (.reg l.reg) a] ++ e)
  | .inc d =>
    if live.cf then (if w = .W64 && f.cf then unary lab d (stepKeepC .add live) else none)
    else if !isWide w then none
    else unary lab d fun x a => some [.movz T1 1 0, .adds (rw w) (.reg x) a (.reg T1)]
  | .dec d =>
    if live.cf then (if w = .W64 && f.cf then unary lab d (stepKeepC .sub live) else none)
    else if !isWide w then none
    else unary lab d fun x a => some [.movz T1 1 0, .subs (rw w) (.reg x) a (.reg T1)]
  | .neg d => if !isWide w then none else unary lab d fun x a => some [.subs (rw w) (.reg x) .XZR a]
  | .shl d c => unary lab d (shiftCode .shl w live c)
  | .shr d c => unary lab d (shiftCode .shr w live c)
  | .sar d c => unary lab d (shiftCode .sar w live c)
  -- the flags of these are open, or not needed here
  | .imul d a b => do
    if live.cf || live.of || !isWide w then none else
    let l ← fetch lab TD a
    let (c, r) ← fetchSrc lab b
    match d.getD a with
    | .reg (.low x _) => some (c ++ l.code ++ [.alu .mul (rw w) (gpr x) (.reg l.reg) r])
    | _ => none
  | .mul s => do
    if live.cf || live.of then none else
    match w with
    | .W64 =>
      let l ← fetch lab TS s
      some (l.code ++ [.alu .mul .W64 TD (.reg (gpr .rax)) (.reg l.reg),
        .umulh (gpr .rdx) (.reg (gpr .rax)) (.reg l.reg), .alu .orr .W64 (gpr .rax) .XZR (.reg TD)])
    | _ => none
  | .div (.reg (.low r _)) => if live = .none then divCode w (.reg (gpr r)) else none
  | .bsr (.low r _) s => do
    if live.cf || live.of || live.sf || !isWide w then none else
    let l ← fetch lab TS s
    -- `31 - clz` or `63 - clz`; a source of 0 leaves the destination
    some (l.code ++ [.alu .orr (rw w) TS .XZR (.reg l.reg), .clz (rw w) TD (.reg TS),
      .movz T1 (BitVec.ofNat 16 (w.bits - 1)) 0, .alu .sub (rw w) TD (.reg T1) (.reg TD),
      .subsi (rw w) .XZR TS 0, .csel .W64 (gpr r) (.reg (gpr r)) (.reg TD) .EQ])
  | _ => none
where
  /-- No flag changes: what is live after is live before. -/
  keep (c : Option (List M)) : Option (List M) := if live.sub f then c else none

/-! ## Directives -/

def trConst : Kraken.X64.ConstExpr → Option Kraken.AArch64.ConstExpr
  | .int64 i => some (.int64 i)
  | _ => none

/-- The live flags at each label. -/
abbrev LabelLive := String → Option Live

def ins (o : Kraken.AArch64.Operation .W64) : ADir := .instr ⟨.W64, o⟩

/-- One directive. `f` holds the flags that are live before it, `live` those that are live after it. -/
def trDir (L : LabelLive) (f live : Live) (d : XDir) : Option (List ADir) :=
  match d with
  | .label l => if L l = some f ∧ live = f then some [.label l] else none
  | .byteArray b => if f = .none ∧ live = .none then some [.byteArray b] else none
  | .word n e => if f = .none ∧ live = .none then (trConst e).map fun e => [.word n e] else none
  | .align a none => if (a == 0) = false ∧ f = .none ∧ live = .none then some [.align a none] else none
  | .instr (.regular .W64 _ op) =>
    match op with
    | .jcc cc l =>
      match cond cc, L l with
      | some (u, c), some t => if u.sub f && t.sub f && live.sub f then some [ins (.B_cond c (.label l))] else none
      | _, _ => none
    | .jmp (.rel (.sub (.label l) .after_current_instruction)) =>
      match L l with
      | some t => if t.sub f then some [ins (.B (.label l))] else none
      | none => none
    | .call (.rel (.sub (.label l) .after_current_instruction)) =>
      -- the return address is the end of this block, two instructions after the `str`
      match L l with
      | some t =>
        if t.sub f ∧ live = .none then
          some [ins (.ADR (xr _ .X30) (.int64 12)), .instr (M.push (.reg .X30) (gpr .rsp)).arm, ins (.BL (.label l))]
        else none
      | none => none
    | .ret => some [.instr (M.pop .X30 (gpr .rsp)).arm, ins (.RET (xr _ .X30))]
    | op => (trOp (fun l => L l = some .none) f live op).bind fun c =>
      if c.isEmpty then none else some (c.map fun m => .instr m.arm)
  | _ => none

/-- The live flags at the start of an annotated program; none at its end. -/
def headLive : List (Live × XDir) → Live
  | [] => .none
  | (f, _) :: _ => f

/-- The blocks of the translated program, one for each directive. -/
def trBlocks (L : LabelLive) : List (Live × XDir) → Option (List (List ADir))
  | [] => some []
  | (f, d) :: rest =>
    match trDir L f (headLive rest) d, trBlocks L rest with
    | some b, some bs => some (b :: bs)
    | _, _ => none

/-- **The translator**: the AArch64 program of an annotated x86-64 program. -/
def translate (L : LabelLive) (p : List (Live × XDir)) : Option Kraken.AArch64.Program :=
  if headLive p = .none then (trBlocks L p).map List.flatten else none

end X86Arm
