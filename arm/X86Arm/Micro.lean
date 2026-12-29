import Kraken.AArch64.Semantics

/-!
# The AArch64 instructions that the translator emits

`M` is a small list of AArch64 instructions whose operands have types that allow only what the encoding allows: a
16-bit immediate is a `BitVec 16`, a scaled load offset a `BitVec 12`, a shift count is below the width. So no
translated instruction can have an immediate that does not fit. (Kraken's semantics does not check this.)

`M.arm` gives the instruction in Kraken's syntax. `Step` is a second description of what the instruction does, over
registers as a function; `X86Arm/MicroSound.lean` proves it from Kraken's semantics.
-/

namespace X86Arm

open Kraken.AArch64 (XReg XRegOrXzr RegWidth MemWidth RegOrZr RegOrSp StatusFlags CondCode)

abbrev AInstr := Kraken.AArch64.Instr
abbrev ADir := Kraken.AArch64.Directive

/-- The three-register operations without flags. -/
inductive Alu | add | sub | and | orr | eor | mul | lslv | lsrv | asrv | udiv
  deriving DecidableEq, Repr

/-- A load or store offset that the encoding has: 12 bits unsigned, in units of the access size, or 9 bits signed. -/
inductive Off
  | scaled (i : BitVec 12)
  | unscaled (i : BitVec 9)
  deriving DecidableEq, Repr

inductive M
  | movz (d : XReg) (i : BitVec 16) (k : Fin 4)
  | movk (d : XReg) (i : BitVec 16) (k : Fin 4)
  | movn (d : XReg) (i : BitVec 16) (k : Fin 4)
  | alu (op : Alu) (w : RegWidth) (d : XReg) (n m : XRegOrXzr)
  /-- 64 bits: `d := n + (m << k)` -/
  | addlsl (d : XReg) (n m : XRegOrXzr) (k : Fin 4)
  /-- 64 bits: `d := n + i`, or `n + (i << 12)` -/
  | addi (d n : XReg) (i : BitVec 12) (hi : Bool)
  | subi (d n : XReg) (i : BitVec 12) (hi : Bool)
  | adds (w : RegWidth) (d n m : XRegOrXzr)
  | subs (w : RegWidth) (d n m : XRegOrXzr)
  | ands (w : RegWidth) (d n m : XRegOrXzr)
  | adcs (w : RegWidth) (d n m : XRegOrXzr)
  | sbcs (w : RegWidth) (d n m : XRegOrXzr)
  /-- `n - i`, for the flags or with a result -/
  | subsi (w : RegWidth) (d : XRegOrXzr) (n : XReg) (i : BitVec 12)
  | lsli (w : RegWidth) (d : XReg) (n : XRegOrXzr) (k : Fin w.bits)
  | lsri (w : RegWidth) (d : XReg) (n : XRegOrXzr) (k : Fin w.bits)
  | asri (w : RegWidth) (d : XReg) (n : XRegOrXzr) (k : Fin w.bits)
  /-- the low 8 (`false`) or 16 (`true`) bits, zero-extended -/
  | uxt (d : XReg) (n : XRegOrXzr) (half : Bool)
  | sxtw (d : XReg) (n : XRegOrXzr)
  /-- the low 8 or 16 bits of `n` into `d`, whose other bits stay -/
  | bfi (d : XReg) (n : XRegOrXzr) (half : Bool)
  | msub (w : RegWidth) (d : XReg) (n m a : XRegOrXzr)
  | umulh (d : XReg) (n m : XRegOrXzr)
  | clz (w : RegWidth) (d : XReg) (n : XRegOrXzr)
  | rev (w : RegWidth) (d : XReg) (n : XRegOrXzr)
  | csel (w : RegWidth) (d : XReg) (n m : XRegOrXzr) (cc : CondCode)
  /-- `d := if cc then 0 else 1` -/
  | csetn (d : XReg) (cc : CondCode)
  | ld (w : MemWidth) (d : XReg) (b : XReg) (o : Off)
  | st (w : MemWidth) (s : XRegOrXzr) (b : XReg) (o : Off)
  /-- `str s, [b, #-8]!` -/
  | push (s : XRegOrXzr) (b : XReg)
  /-- `ldr d, [b], #8` -/
  | pop (d : XReg) (b : XReg)
  | adrp (d : XReg) (l : String)
  | addlo (d n : XReg) (l : String)
  | nop
  deriving DecidableEq, Repr

/-! ## In Kraken's syntax -/

/-- A register in the form that Kraken's instructions take. -/
@[reducible] def zr (w : RegWidth) (r : XRegOrXzr) : RegOrZr w := .low r w
@[reducible] def xr (w : RegWidth) (r : XReg) : RegOrZr w := .low (.reg r) w
@[reducible] def spr (w : RegWidth) (r : XReg) : RegOrSp w := .low (.reg r) w

def nat64 (n : Nat) : Int64 := Int64.ofNat n

def movShift : Fin 4 → Kraken.AArch64.MovShift .W64
  | 0 => .LSL0 | 1 => .LSL16 | 2 => .LSL32 | 3 => .LSL48

/-- The register `m`, not shifted. -/
@[reducible] def plain {w : RegWidth} (m : XRegOrXzr) : Kraken.AArch64.ShiftRegExpr w := ⟨zr w m, 0, .LSL⟩

@[reducible] def immOp (i : BitVec 12) (hi : Bool) : Kraken.AArch64.ExtOrImmReg :=
  .imm ⟨.int64 (nat64 i.toNat), if hi then .S12 else .S0⟩

/-- The offset in bytes. -/
def Off.bytes (w : MemWidth) : Off → Int64
  | .scaled i => nat64 (i.toNat * w.bytes)
  | .unscaled i => Int64.ofInt i.toInt

def ldArm (w : MemWidth) (d b : XReg) (o : Off) : AInstr :=
  match o with
  | .scaled _ =>
    let a : Kraken.AArch64.AddrExpr := ⟨spr .W64 b, .imm ⟨.int64 (o.bytes w), none⟩⟩
    match w with
    | .W8 => ⟨.W32, .LDRB (xr _ d) a⟩
    | .W16 => ⟨.W32, .LDRH (xr _ d) a⟩
    | .W32 => ⟨.W32, .LDR (xr _ d) (.addr a)⟩
    | .W64 => ⟨.W64, .LDR (xr _ d) (.addr a)⟩
  | .unscaled _ =>
    let a : Kraken.AArch64.UnscaledAddrExpr := ⟨spr .W64 b, .int64 (o.bytes w)⟩
    match w with
    | .W8 => ⟨.W32, .LDURB (xr _ d) a⟩
    | .W16 => ⟨.W32, .LDURH (xr _ d) a⟩
    | .W32 => ⟨.W32, .LDUR (xr _ d) a⟩
    | .W64 => ⟨.W64, .LDUR (xr _ d) a⟩

def stArm (w : MemWidth) (s : XRegOrXzr) (b : XReg) (o : Off) : AInstr :=
  match o with
  | .scaled _ =>
    let a : Kraken.AArch64.AddrExpr := ⟨spr .W64 b, .imm ⟨.int64 (o.bytes w), none⟩⟩
    match w with
    | .W8 => ⟨.W32, .STRB (zr _ s) a⟩
    | .W16 => ⟨.W32, .STRH (zr _ s) a⟩
    | .W32 => ⟨.W32, .STR (zr _ s) a⟩
    | .W64 => ⟨.W64, .STR (zr _ s) a⟩
  | .unscaled _ =>
    let a : Kraken.AArch64.UnscaledAddrExpr := ⟨spr .W64 b, .int64 (o.bytes w)⟩
    match w with
    | .W8 => ⟨.W32, .STURB (zr _ s) a⟩
    | .W16 => ⟨.W32, .STURH (zr _ s) a⟩
    | .W32 => ⟨.W32, .STUR (zr _ s) a⟩
    | .W64 => ⟨.W64, .STUR (zr _ s) a⟩

def aluArm (op : Alu) (w : RegWidth) (d : XReg) (n m : XRegOrXzr) : AInstr :=
  ⟨w, match op with
    | .add => .ADD_s (xr w d) (zr w n) (plain m)
    | .sub => .SUB_s (xr w d) (zr w n) (plain m)
    | .and => .AND_s (xr w d) (zr w n) (plain m)
    | .orr => .ORR_s (xr w d) (zr w n) (plain m)
    | .eor => .EOR_s (xr w d) (zr w n) (plain m)
    | .mul => .MADD (xr w d) (zr w n) (zr w m) (zr w .XZR)
    | .lslv => .LSLV (xr w d) (zr w n) (zr w m)
    | .lsrv => .LSRV (xr w d) (zr w n) (zr w m)
    | .asrv => .ASRV (xr w d) (zr w n) (zr w m)
    | .udiv => .UDIV (xr w d) (zr w n) (zr w m)⟩

/-- The instruction in Kraken's syntax. -/
def M.arm : M → AInstr
  | .movz d i k => ⟨.W64, .MOVZ (xr _ d) (.int64 (nat64 i.toNat)) (movShift k)⟩
  | .movk d i k => ⟨.W64, .MOVK (xr _ d) (.int64 (nat64 i.toNat)) (movShift k)⟩
  | .movn d i k => ⟨.W64, .MOVN (xr _ d) (.int64 (nat64 i.toNat)) (movShift k)⟩
  | .alu op w d n m => aluArm op w d n m
  | .addlsl d n m k => ⟨.W64, .ADD_s (xr _ d) (zr _ n) ⟨zr _ m, nat64 k.val, .LSL⟩⟩
  | .addi d n i hi => ⟨.W64, .ADD_e (spr _ d) (spr _ n) (immOp i hi)⟩
  | .subi d n i hi => ⟨.W64, .SUB_e (spr _ d) (spr _ n) (immOp i hi)⟩
  | .adds w d n m => ⟨w, .ADDS_s (zr w d) (zr w n) (plain m)⟩
  | .subs w d n m => ⟨w, .SUBS_s (zr w d) (zr w n) (plain m)⟩
  | .ands w d n m => ⟨w, .ANDS_s (zr w d) (zr w n) (plain m)⟩
  | .adcs w d n m => ⟨w, .ADCS (zr w d) (zr w n) (zr w m)⟩
  | .sbcs w d n m => ⟨w, .SBCS (zr w d) (zr w n) (zr w m)⟩
  | .subsi w d n i => ⟨w, .SUBS_e (zr w d) (spr w n) (immOp i false)⟩
  | .lsli w d n k => ⟨w, .UBFM (xr w d) (zr w n) ((w.bits - k.val) % w.bits) (w.bits - 1 - k.val)⟩
  | .lsri w d n k => ⟨w, .UBFM (xr w d) (zr w n) k.val (w.bits - 1)⟩
  | .asri w d n k => ⟨w, .SBFM (xr w d) (zr w n) k.val (w.bits - 1)⟩
  | .uxt d n half => ⟨.W32, .UBFM (xr _ d) (zr _ n) 0 (if half then 15 else 7)⟩
  | .sxtw d n => ⟨.W64, .SBFM (xr _ d) (zr _ n) 0 31⟩
  | .bfi d n half => ⟨.W64, .BFM (xr _ d) (zr _ n) 0 (if half then 15 else 7)⟩
  | .msub w d n m a => ⟨w, .MSUB (xr w d) (zr w n) (zr w m) (zr w a)⟩
  | .umulh d n m => ⟨.W64, .UMULH (xr _ d) (zr _ n) (zr _ m)⟩
  | .clz w d n => ⟨w, .CLZ (xr w d) (zr w n)⟩
  | .rev w d n => ⟨w, .REV (xr w d) (zr w n)⟩
  | .csel w d n m cc => ⟨w, .CSEL (xr w d) (zr w n) (zr w m) cc⟩
  | .csetn d cc => ⟨.W64, .CSINC (xr _ d) (zr _ .XZR) (zr _ .XZR) cc⟩
  | .ld w d b o => ldArm w d b o
  | .st w s b o => stArm w s b o
  | .push s b => ⟨.W64, .STR (zr _ s) ⟨spr _ b, .imm ⟨.int64 (-8), some .Pre⟩⟩⟩
  | .pop d b => ⟨.W64, .LDR (xr _ d) (.addr ⟨spr _ b, .imm ⟨.int64 8, some .Post⟩⟩)⟩
  | .adrp d l => ⟨.W64, .ADRP (xr _ d) (.label l)⟩
  | .addlo d n l => ⟨.W64, .ADD_e (spr _ d) (spr _ n) (.imm ⟨.lo12 (.label l), .S0⟩)⟩
  | .nop => ⟨.W64, .NOP⟩

end X86Arm
