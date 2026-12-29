import X86Arm.Bits
import X86Arm.Micro
import X86Arm.Access

/-!
# What the emitted instructions do

`M.Step` says what an instruction of `M` does, with the registers as a function (`AState`). `M.sound` proves it from
Kraken's semantics of AArch64.
-/

namespace X86Arm

open Kraken (Labels label!)
open Kraken.AArch64 (XReg XRegOrXzr RegWidth MemWidth StatusFlags CondCode)

abbrev AData := Kraken.AArch64.MachineData

/-- A machine state without the stack pointer, which translated code does not use. -/
structure AState where
  reg : XReg → BitVec 64
  fl : StatusFlags
  mem : DataMem

def abs (t : AData) : AState := ⟨fun r => (t.regs.getXReg r).toBitVec, t.status, t.dmem⟩

namespace AState

def get (a : AState) : XRegOrXzr → BitVec 64
  | .reg r => a.reg r
  | .XZR => 0

/-- The low bits of a register, as an instruction of the width `w` reads it. -/
def gw (a : AState) (w : RegWidth) (r : XRegOrXzr) : BitVec w.bits := (a.get r).setWidth w.bits

def set (a : AState) (d : XReg) (v : BitVec 64) : AState :=
  { a with reg := fun r => if r = d then v else a.reg r }

def setz (a : AState) (d : XRegOrXzr) (v : BitVec 64) : AState :=
  match d with
  | .reg d => a.set d v
  | .XZR => a

def flags (a : AState) (f : StatusFlags) : AState := { a with fl := f }

end AState

/-- The values of the operations without flags. -/
def Alu.eval : Alu → {n : Nat} → BitVec n → BitVec n → BitVec n
  | .add, _, a, b => a + b
  | .sub, _, a, b => a - b
  | .and, _, a, b => a &&& b
  | .orr, _, a, b => a ||| b
  | .eor, _, a, b => a ^^^ b
  | .mul, _, a, b => a * b
  | .lslv, n, a, b => a <<< (b.toNat % n)
  | .lsrv, n, a, b => a >>> (b.toNat % n)
  | .asrv, n, a, b => a.sshiftRight (b.toNat % n)
  | .udiv, _, a, b => a / b

/-- The value of an offset. -/
def Off.val (w : MemWidth) : Off → BitVec 64
  | .scaled i => BitVec.ofNat 64 (i.toNat * w.bytes)
  | .unscaled i => i.signExtend 64

def lowBits (half : Bool) : BitVec 64 := if half then 0xffff#64 else 0xff#64

def shImm (i : BitVec 12) (hi : Bool) : BitVec 64 := if hi then i.setWidth 64 <<< 12 else i.setWidth 64

/-- The flags of an addition with a carry. -/
def adcFlags {n : Nat} (x y : BitVec n) (c : Bool) : StatusFlags :=
  let r := x + y + BitVec.ofNat n c.toNat
  ⟨r.msb, r == 0, decide (2 ^ n ≤ x.toNat + y.toNat + c.toNat), decide (r.toInt ≠ x.toInt + y.toInt + c.toNat)⟩

/-- The flags of a subtraction with a borrow: `C` says that there was none. -/
def sbcFlags {n : Nat} (x y : BitVec n) (c : Bool) : StatusFlags :=
  let r := x - y - BitVec.ofNat n (!c).toNat
  ⟨r.msb, r == 0, decide (y.toNat + (!c).toNat ≤ x.toNat), decide (r.toInt ≠ x.toInt - y.toInt - (!c).toNat)⟩

def revBytes : (w : RegWidth) → BitVec w.bits → BitVec w.bits
  | .W32, v => v.extractLsb' 0 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 24 8
  | .W64, v => v.extractLsb' 0 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 24 8 ++
      v.extractLsb' 32 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 56 8

/-- What an instruction without a memory access does. `A` gives the addresses of labels. -/
def M.exec (A : String → Int64) (a : AState) : M → AState
  | .movz d i k => a.set d (i.setWidth 64 <<< (16 * k.val))
  | .movk d i k => a.set d ((a.reg d &&& ~~~(0xffff#64 <<< (16 * k.val))) ||| (i.setWidth 64 <<< (16 * k.val)))
  | .movn d i k => a.set d (~~~(i.setWidth 64 <<< (16 * k.val)))
  | .alu op w d n m => a.set d ((op.eval (a.gw w n) (a.gw w m)).setWidth 64)
  | .addlsl d n m k => a.set d (a.get n + a.get m <<< k.val)
  | .addi d n i hi => a.set d (a.reg n + shImm i hi)
  | .subi d n i hi => a.set d (a.reg n - shImm i hi)
  | .adds w d n m =>
    let r := a.gw w n + a.gw w m
    (a.flags (.adds r (a.gw w n) (a.gw w m))).setz d (r.setWidth 64)
  | .subs w d n m =>
    let r := a.gw w n - a.gw w m
    (a.flags (.subs r (a.gw w n) (a.gw w m))).setz d (r.setWidth 64)
  | .ands w d n m =>
    let r := a.gw w n &&& a.gw w m
    (a.flags ⟨r.msb, r == 0, false, false⟩).setz d (r.setWidth 64)
  | .adcs w d n m =>
    (a.flags (adcFlags (a.gw w n) (a.gw w m) a.fl.c)).setz d
      ((a.gw w n + a.gw w m + BitVec.ofNat w.bits a.fl.c.toNat).setWidth 64)
  | .sbcs w d n m =>
    (a.flags (sbcFlags (a.gw w n) (a.gw w m) a.fl.c)).setz d
      ((a.gw w n - a.gw w m - BitVec.ofNat w.bits (!a.fl.c).toNat).setWidth 64)
  | .subsi w d n i =>
    let r := a.gw w (.reg n) - i.setWidth w.bits
    (a.flags (.subs r (a.gw w (.reg n)) (i.setWidth w.bits))).setz d (r.setWidth 64)
  | .lsli w d n k => a.set d ((a.gw w n <<< k.val).setWidth 64)
  | .lsri w d n k => a.set d ((a.gw w n >>> k.val).setWidth 64)
  | .asri w d n k => a.set d (((a.gw w n).sshiftRight k.val).setWidth 64)
  | .uxt d n half => a.set d (a.get n &&& lowBits half)
  | .sxtw d n => a.set d (((a.get n).setWidth 32).signExtend 64)
  | .bfi d n half => a.set d ((a.reg d &&& ~~~lowBits half) ||| (a.get n &&& lowBits half))
  | .msub w d n m b => a.set d ((a.gw w b - a.gw w n * a.gw w m).setWidth 64)
  | .umulh d n m => a.set d (BitVec.ofNat 64 ((a.get n).toNat * (a.get m).toNat / 2 ^ 64))
  | .clz w d n => a.set d ((a.gw w n).clz.setWidth 64)
  | .rev w d n => a.set d ((revBytes w (a.gw w n)).setWidth 64)
  | .csel w d n m cc => a.set d ((if cc.interp a.fl then a.gw w n else a.gw w m).setWidth 64)
  | .csetn d cc => a.set d (if cc.interp a.fl then 0 else 1)
  | .adrp d l => a.set d ((A l).toBitVec &&& ~~~0xfff#64)
  | .addlo d n l => a.set d (a.reg n + ((A l).toBitVec &&& 0xfff#64))
  | .nop | .ld .. | .st .. | .push .. | .pop .. => a

/-- **What an instruction does**: the states before and after, and that its access lies where it may. -/
def M.Step (A : String → Int64) (Rd Wr : Nat → Prop) (m : M) (a a' : AState) : Prop :=
  match m with
  | .ld w d b o =>
    let ad := a.reg b + o.val w
    BytesIn Rd ad (UInt64.ofNat w.bytes) ∧
      ∃ i, Mem.loadInt a.mem ad w.bytes = some i ∧ a' = a.set d ((BitVec.ofInt w.bits i).setWidth 64)
  | .st w s b o =>
    let ad := a.reg b + o.val w
    BytesIn Wr ad (UInt64.ofNat w.bytes) ∧ (Mem.loadInt a.mem ad w.bytes).isSome ∧
      a' = { a with mem := Mem.storeInt a.mem ad w.bytes ((a.get s).setWidth w.bits).toInt }
  | .push s b =>
    let ad := a.reg b - 8
    BytesIn Wr ad 8 ∧ (Mem.loadInt a.mem ad 8).isSome ∧
      a' = { a.set b ad with mem := Mem.storeInt a.mem ad 8 (a.get s).toInt }
  | .pop d b =>
    let ad := a.reg b
    BytesIn Rd ad 8 ∧ ∃ i, Mem.loadInt a.mem ad 8 = some i ∧ a' = (a.set b (ad + 8)).set d (BitVec.ofInt 64 i)
  | m => a' = m.exec A a

/-- A list of instructions, one after the other. -/
def Steps (A : String → Int64) (Rd Wr : Nat → Prop) : List M → AState → AState → Prop
  | [], a, a' => a' = a
  | m :: ms, a, a' => ∃ b, m.Step A Rd Wr a b ∧ Steps A Rd Wr ms b a'

theorem Steps.append {A Rd Wr} {c d : List M} {a b e : AState} (h : Steps A Rd Wr c a b) (h' : Steps A Rd Wr d b e) :
    Steps A Rd Wr (c ++ d) a e := by
  induction c generalizing a with
  | nil => cases h; exact h'
  | cons m c ih =>
    obtain ⟨x, h1, h2⟩ := h
    exact ⟨x, h1, ih h2⟩

/-- The label that an instruction names. -/
def M.lab : M → Option String
  | .adrp _ l | .addlo _ _ l => some l
  | _ => none

/-! ## From Kraken's semantics -/

section
open Kraken.AArch64

theorem getX_setX (s : Reg64s) (d r : XReg) (v : BitVec 64) :
    ((s.setXReg d v).getXReg r).toBitVec = if r = d then v else (s.getXReg r).toBitVec := by
  cases d <;> cases r <;> rfl

theorem abs_get (t : AData) (r : XRegOrXzr) : (abs t).get r = t.regs.getRegOrZr64 r := by
  cases r <;> rfl

@[simp] theorem take_eq {n : Nat} (x : BitVec n) (k : Nat) : x.take k = x.setWidth k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.take, BitVec.getLsbD_extractLsb', hi]

theorem getZr (t : AData) (w : RegWidth) (r : XRegOrXzr) : t.regs.getRegOrZr (zr w r) = (abs t).gw w r := by
  cases r <;> simp [Reg64s.getRegOrZr, RegOrZr.base, AState.gw, abs_get]

theorem getSp (t : AData) (w : RegWidth) (r : XReg) : t.regs.getRegOrSp (spr w r) = (abs t).gw w (.reg r) := by
  simp [Reg64s.getRegOrSp, RegOrSp.base, AState.gw, Reg64s.getRegOrSp64, AState.get, abs]

theorem setZr (t : AData) (w : RegWidth) (r : XRegOrXzr) (v : BitVec w.bits) :
    abs { t with regs := t.regs.setRegOrZr (zr w r) v } = (abs t).setz r (v.setWidth 64) := by
  cases r <;> cases w <;>
    simp [Reg64s.setRegOrZr, Reg64s.setRegOrZr64, AState.setz, AState.set, abs, getX_setX]

theorem setSp (t : AData) (w : RegWidth) (r : XReg) (v : BitVec w.bits) :
    abs { t with regs := t.regs.setRegOrSp (spr w r) v } = (abs t).set r (v.setWidth 64) := by
  cases w <;>
    simp [Reg64s.setRegOrSp, Reg64s.setRegOrSp64, AState.set, abs, getX_setX]

/-- Every run through the instruction `i` from `t` goes on at `t'`. -/
def Runs [Labels] (Rd Wr : Nat → Prop) (i : AInstr) (t t' : AData) : Prop :=
  ∀ (p : Std.Rco Int64) (next : AData → Effects) (jmp : Int64 → AData → Effects) (Ex : Std.Rco Int64 → Prop)
    (post : MachineState → Prop), Ex p → AllP Rd Wr Ex post (next t') → AllP Rd Wr Ex post (i.interp t p next jmp)

/-- The state `t` with the registers, flags and memory of `a`. -/
def upd (t : AData) (a : AState) : AData :=
  let r (x : XReg) : UInt64 := .ofBitVec (a.reg x)
  { regs := ⟨r .X0, r .X1, r .X2, r .X3, r .X4, r .X5, r .X6, r .X7, r .X8, r .X9, r .X10, r .X11, r .X12, r .X13,
      r .X14, r .X15, r .X16, r .X17, r .X18, r .X19, r .X20, r .X21, r .X22, r .X23, r .X24, r .X25, r .X26, r .X27,
      r .X28, r .X29, r .X30, t.regs.SP⟩
    status := a.fl, dmem := a.mem }

theorem abs_upd (t : AData) (a : AState) : abs (upd t a) = a := by
  cases a
  simp only [abs, upd, AState.mk.injEq, and_true]
  funext r
  cases r <;> rfl

theorem eq_upd {t s : AData} (h : s.regs.SP = t.regs.SP) : s = upd t (abs s) := by
  cases s with | mk regs fl mem => cases regs; simp_all [upd, abs, Reg64s.getXReg]

theorem upd_eq {t s : AData} {a : AState} (h : s.regs.SP = t.regs.SP) (e : abs s = a) : upd t a = s := by
  rw [eq_upd h, e]

theorem sp_setZr (s : Reg64s) (w : RegWidth) (r : XRegOrXzr) (v : BitVec w.bits) :
    (s.setRegOrZr (zr w r) v).SP = s.SP := by
  cases w <;> cases r with
  | XZR => rfl
  | reg r => cases r <;> rfl

theorem sp_setSp (s : Reg64s) (w : RegWidth) (r : XReg) (v : BitVec w.bits) :
    (s.setRegOrSp (spr w r) v).SP = s.SP := by
  cases w <;> cases r <;> rfl

/-- `op` from `t` always goes on, in a state that `abs` shows as `a`. -/
def Goes [Labels] {w : RegWidth} (op : Operation w) (t : AData) (a : AState) : Prop :=
  ∀ (p : Std.Rco Int64) (next : AData → Effects) (jmp : Int64 → AData → Effects),
    ∃ s, op.interp p t next jmp = next s ∧ abs s = a ∧ s.regs.SP = t.regs.SP

theorem Goes.runs [Labels] {Rd Wr : Nat → Prop} {w : RegWidth} {op : Operation w} {t : AData} {a : AState}
    (h : Goes op t a) : ∃ t', abs t' = a ∧ Runs Rd Wr ⟨w, op⟩ t t' := by
  refine ⟨upd t a, abs_upd t a, fun p next jmp Ex post hp hn => ⟨hp, ?_⟩⟩
  obtain ⟨s, h1, h2, h3⟩ := h p next jmp
  show AllP Rd Wr Ex post (op.interp p t next jmp)
  rw [h1, eq_upd h3, h2]
  exact hn

/-- An operation that writes a register, and perhaps the flags. -/
theorem goes_zr [Labels] {w : RegWidth} {op : Operation w} {t : AData} (d : XRegOrXzr) (v : BitVec w.bits)
    (fl : StatusFlags)
    (h : ∀ p next jmp, op.interp p t next jmp =
      next { t with regs := t.regs.setRegOrZr (zr w d) v, status := fl }) :
    Goes op t (((abs t).flags fl).setz d (v.setWidth 64)) :=
  fun p next jmp => ⟨_, h p next jmp, setZr { t with status := fl } w d v, sp_setZr ..⟩

theorem goes_sp [Labels] {w : RegWidth} {op : Operation w} {t : AData} (d : XReg) (v : BitVec w.bits)
    (h : ∀ p next jmp, op.interp p t next jmp = next { t with regs := t.regs.setRegOrSp (spr w d) v }) :
    Goes op t ((abs t).set d (v.setWidth 64)) :=
  fun p next jmp => ⟨_, h p next jmp, setSp t w d v, sp_setSp ..⟩

theorem Goes.to [Labels] {w : RegWidth} {op : Operation w} {t : AData} {a b : AState} (h : Goes op t a) (e : a = b) :
    Goes op t b := e ▸ h

theorem ofInt_nat64 (w n : Nat) (h : n < 2 ^ 63) : BitVec.ofInt w (nat64 n).toInt = BitVec.ofNat w n := by
  have : (nat64 n).toInt = n := by
    rw [nat64, Int64.toInt_ofNat_of_lt (by simpa using h)]
  rw [this, BitVec.ofInt_natCast]

theorem ofNat_toNat (w : Nat) {n : Nat} (i : BitVec n) : BitVec.ofNat w i.toNat = i.setWidth w := by
  apply BitVec.eq_of_toNat_eq; simp

theorem movShift_nat (k : Fin 4) : (movShift k).toNat = 16 * k.val := by
  match k with
  | 0 | 1 | 2 | 3 => rfl

theorem mask16 (i : BitVec 16) : i.setWidth 64 &&& 0xffff#64 = i.setWidth 64 := by bits

theorem ubfm_lsl32 (x : BitVec 32) (k : Nat) (hk : k < 32) :
    (evalUBFM (w := .W32) x ((32 - k) % 32) (31 - k) : BitVec 32) = x <<< k := by
  show (if (31 - k) % 32 ≥ (32 - k) % 32 % 32 then
      ((x >>> ((32 - k) % 32 % 32)).take ((31 - k) % 32 - (32 - k) % 32 % 32 + 1)).zeroExtend 32
    else ((x.take ((31 - k) % 32 + 1)).zeroExtend 32) <<< (32 - (32 - k) % 32 % 32) : BitVec 32) = _
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · rw [if_pos (by omega)]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [take_eq]
  · rw [if_neg (by omega), show 32 - (32 - k) % 32 % 32 = k by omega, show (31 - k) % 32 + 1 = 32 - k by omega]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [take_eq, BitVec.truncate_eq_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    by_cases h : i < k
    · simp [h]
    · simp [h, hi, show i - k < 32 by omega, show i - k < 32 - k by omega]

theorem ubfm_lsr32 (x : BitVec 32) (k : Nat) (hk : k < 32) :
    (evalUBFM (w := .W32) x k 31 : BitVec 32) = x >>> k := by
  show (if 31 % 32 ≥ k % 32 then ((x >>> (k % 32)).take (31 % 32 - k % 32 + 1)).zeroExtend 32
    else _ : BitVec 32) = _
  rw [if_pos (by omega), show k % 32 = k by omega, show 31 % 32 - k + 1 = 32 - k by omega]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [take_eq, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi]
  by_cases h : i < 32 - k
  · simp [h]
  · simp [h, BitVec.getLsbD_of_ge x (k + i) (by omega)]

theorem sbfm_asr32 (x : BitVec 32) (k : Nat) (hk : k < 32) :
    (evalSBFM (w := .W32) x k 31 : BitVec 32) = x.sshiftRight k := by
  show (if 31 % 32 ≥ k % 32 then ((x >>> (k % 32)).take (31 % 32 - k % 32 + 1)).signExtend 32
    else _ : BitVec 32) = _
  rw [if_pos (by omega), show k % 32 = k by omega, show 31 % 32 - k + 1 = 32 - k by omega]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [take_eq, BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_sshiftRight, hi, BitVec.msb_eq_getLsbD_last]
  by_cases h : i < 32 - k
  · simp [h, show k + i < 32 by omega]; omega
  · simp [h, show ¬ k + i < 32 by omega, show 32 - k - 1 < 32 - k by omega, show k + (32 - k - 1) = 31 by omega]
    omega

theorem ubfm_lsl64 (x : BitVec 64) (k : Nat) (hk : k < 64) :
    (evalUBFM (w := .W64) x ((64 - k) % 64) (63 - k) : BitVec 64) = x <<< k := by
  show (if (63 - k) % 64 ≥ (64 - k) % 64 % 64 then
      ((x >>> ((64 - k) % 64 % 64)).take ((63 - k) % 64 - (64 - k) % 64 % 64 + 1)).zeroExtend 64
    else ((x.take ((63 - k) % 64 + 1)).zeroExtend 64) <<< (64 - (64 - k) % 64 % 64) : BitVec 64) = _
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · rw [if_pos (by omega)]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [take_eq]
  · rw [if_neg (by omega), show 64 - (64 - k) % 64 % 64 = k by omega, show (63 - k) % 64 + 1 = 64 - k by omega]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [take_eq, BitVec.truncate_eq_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    by_cases h : i < k
    · simp [h]
    · simp [h, hi, show i - k < 64 by omega, show i - k < 64 - k by omega]

theorem ubfm_lsr64 (x : BitVec 64) (k : Nat) (hk : k < 64) :
    (evalUBFM (w := .W64) x k 63 : BitVec 64) = x >>> k := by
  show (if 63 % 64 ≥ k % 64 then ((x >>> (k % 64)).take (63 % 64 - k % 64 + 1)).zeroExtend 64
    else _ : BitVec 64) = _
  rw [if_pos (by omega), show k % 64 = k by omega, show 63 % 64 - k + 1 = 64 - k by omega]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [take_eq, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi]
  by_cases h : i < 64 - k
  · simp [h]
  · simp [h, BitVec.getLsbD_of_ge x (k + i) (by omega)]

theorem sbfm_asr64 (x : BitVec 64) (k : Nat) (hk : k < 64) :
    (evalSBFM (w := .W64) x k 63 : BitVec 64) = x.sshiftRight k := by
  show (if 63 % 64 ≥ k % 64 then ((x >>> (k % 64)).take (63 % 64 - k % 64 + 1)).signExtend 64
    else _ : BitVec 64) = _
  rw [if_pos (by omega), show k % 64 = k by omega, show 63 % 64 - k + 1 = 64 - k by omega]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [take_eq, BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_sshiftRight, hi, BitVec.msb_eq_getLsbD_last]
  by_cases h : i < 64 - k
  · simp [h, show k + i < 64 by omega]; omega
  · simp [h, show ¬ k + i < 64 by omega, show 64 - k - 1 < 64 - k by omega, show k + (64 - k - 1) = 63 by omega]
    omega
theorem sbfm_sxtw (x : BitVec 64) : evalSBFM (w := .W64) x 0 31 = (x.setWidth 32).signExtend 64 := by
  simp [evalSBFM]

theorem bfm_low (x y : BitVec 64) (half : Bool) : evalBFM (w := .W64) x y 0 (if half then 15 else 7) =
    (x &&& ~~~lowBits half) ||| (y &&& lowBits half) := by
  cases half <;> simp [evalBFM, lowBits]

theorem ubfm_low (x : BitVec 32) (half : Bool) : evalUBFM (w := .W32) x 0 (if half then 15 else 7) =
    x &&& (lowBits half).setWidth 32 := by
  cases half <;> simp [evalUBFM, lowBits] <;> bits

theorem adc_flags (w : RegWidth) (x y : BitVec w.bits) (c : Bool) :
    (let r := x + y + BitVec.ofNat w.bits c.toNat
     StatusFlags.from_result r {
      c := r.unsigned != x.unsigned + y.unsigned + (if c then 1 else 0 : Int)
      v := r.signed != x.signed + y.signed + (if c then 1 else 0 : Int) }) = adcFlags x y c := by
  have h1 := x.isLt
  have h2 := y.isLt
  simp only [StatusFlags.from_result, adcFlags, BitVec.unsigned, BitVec.signed, StatusFlags.mk.injEq]
  refine ⟨trivial, rfl, ?_, ?_⟩
  · rw [Bool.eq_iff_iff]
    cases w <;> cases c <;> simp [BitVec.toNat_add] at * <;> omega
  · rw [Bool.eq_iff_iff]
    cases c <;> simp

theorem sbc_flags (w : RegWidth) (x y : BitVec w.bits) (c : Bool) :
    (let r := x - y - BitVec.ofNat w.bits (!c).toNat
     StatusFlags.from_result r {
      c := decide (x.unsigned ≥ y.unsigned + (if c then 0 else 1 : Int))
      v := r.signed != x.signed - y.signed - (if c then 0 else 1 : Int) }) = sbcFlags x y c := by
  simp only [StatusFlags.from_result, sbcFlags, BitVec.unsigned, BitVec.signed, StatusFlags.mk.injEq]
  refine ⟨trivial, rfl, ?_, ?_⟩
  · rw [Bool.eq_iff_iff]
    cases c <;> simp <;> omega
  · rw [Bool.eq_iff_iff]
    cases c <;> simp

theorem umulh_val (x y : BitVec 64) :
    (BitVec.ofInt (64 + 64) (x.unsigned * y.unsigned)).extractLsb' 64 64 =
      BitVec.ofNat 64 (x.toNat * y.toNat / 2 ^ 64) := by
  have h : x.unsigned * y.unsigned = ((x.toNat * y.toNat : Nat) : Int) := by simp [BitVec.unsigned]
  rw [h, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  have h1 := x.isLt
  have h2 := y.isLt
  have h3 : x.toNat * y.toNat < 2 ^ 128 := by
    have := Nat.mul_lt_mul'' h1 h2; omega
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (a := x.toNat * y.toNat) (by simpa using h3)]

theorem lo12_val (a : Int64) : BitVec.ofInt 64 (Int64.toInt (Int64.ofNat (BitVec.ofInt 64 (Int64.toInt a) &&& 0xFFF#64).toNat))
    = a.toBitVec &&& 0xfff#64 := by
  rw [Int64.toInt_ofNat_of_lt]
  · rw [BitVec.ofInt_natCast, ofNat_toNat]; simp
  · have : (BitVec.ofInt 64 (Int64.toInt a) &&& 0xFFF#64) ≤ 0xFFF#64 := by
      rw [BitVec.le_def, BitVec.toNat_and]; exact Nat.and_le_right
    have := BitVec.le_def.mp this
    simp at this ⊢; omega

theorem rev32 (v : BitVec 32) :
        (let step1 := ((v &&& 0x00FF00FF#32) <<< 8) ||| ((v &&& 0xFF00FF00#32) >>> 8)
        ((step1 &&& 0x0000FFFF#32) <<< 16) ||| ((step1 &&& 0xFFFF0000#32) >>> 16)) = revBytes .W32 v := by
  simp only [revBytes]; each_bit
theorem rev64 (v : BitVec 64) :
        (let step1 := ((v &&& 0x00FF00FF00FF00FF#64) <<< 8) ||| ((v &&& 0xFF00FF00FF00FF00#64) >>> 8)
        let step2 := ((step1 &&& 0x0000FFFF0000FFFF#64) <<< 16) ||| ((step1 &&& 0xFFFF0000FFFF0000#64) >>> 16)
        ((step2 &&& 0x00000000FFFFFFFF#64) <<< 32) ||| ((step2 &&& 0xFFFFFFFF00000000#64) >>> 32)) = revBytes .W64 v := by
  simp only [revBytes]; each_bit

variable [Labels] {A : String → Int64}

theorem plain_interp {w : RegWidth} (m : XRegOrXzr) (t : AData) (p : Std.Rco Int64) :
    (plain m : ShiftRegExpr w).interp t.regs p = (abs t).gw w m := by
  simp [ShiftRegExpr.interp, plain, getZr]

theorem imm_interp {w : RegWidth} (i : BitVec 12) (hi : Bool) (t : AData) (p : Std.Rco Int64) :
    ((immOp i hi).interp t.regs p : w.type) = (shImm i hi).setWidth w.bits := by
  have h : i.toNat < 2 ^ 63 := by omega
  have h' : (nat64 i.toNat).toInt = i.toNat := by rw [nat64, Int64.toInt_ofNat_of_lt (by simpa using h)]
  cases hi
  · simp only [ExtOrImmReg.interp, immOp, ConstExpr.interp!, shImm, ofInt_nat64 _ _ h, ofNat_toNat]
    cases w <;> simp
  · simp only [ExtOrImmReg.interp, immOp, ConstExpr.interp!, shImm, h', if_true]
    rw [show ((i.toNat : Int) <<< 12) = ((i.toNat <<< 12 : Nat) : Int) from rfl, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    have := i.isLt
    cases w <;> simp [Nat.shiftLeft_eq] <;> omega


theorem flags_self (a : AState) : a.flags a.fl = a := rfl

theorem goes_mov16 (i : BitVec 16) (k : Fin 4) (t : AData) (p : Std.Rco Int64) :
    ((BitVec.ofInt 64 (Int64.toInt ((ConstExpr.int64 (nat64 i.toNat)).interp! p))) &&& 0xFFFF#64) <<< (movShift k).toNat
      = i.setWidth 64 <<< (16 * k.val) := by
  rw [ConstExpr.interp!, ofInt_nat64 _ _ (show i.toNat < 2 ^ 63 by omega), movShift_nat, ofNat_toNat, mask16]

theorem gw64 (a : AState) (r : XRegOrXzr) : a.gw .W64 r = a.get r := by simp [AState.gw]

/-- The instructions that touch neither memory nor control. -/
def M.isAlu : M → Bool
  | .ld .. | .st .. | .push .. | .pop .. => false
  | _ => true

theorem goes_exec (m : M) (hm : m.isAlu) (hA : ∀ l, m.lab = some l → label! l = A l) (t : AData) :
    Goes m.arm.operation t (m.exec A (abs t)) := by
  cases m with
  | movz d i k =>
    refine (goes_zr (.reg d) (i.setWidth 64 <<< (16 * k.val)) t.status fun p next jmp => ?_).to (by simp [M.exec]; rfl)
    simp only [M.arm, Operation.interp, MachineData.setRegOrZr]
    exact congrArg (fun v => next { t with regs := t.regs.setRegOrZr (xr .W64 d) v }) (goes_mov16 i k t p)
  | movk d i k =>
    refine (goes_zr (.reg d) ((abs t).gw .W64 (.reg d) &&& ~~~(0xffff#64 <<< (16 * k.val)) |||
      (i.setWidth 64 <<< (16 * k.val))) t.status fun p next jmp => ?_).to (by simp [M.exec, gw64]; rfl)
    simp only [M.arm, Operation.interp, MachineData.setRegOrZr]
    have := goes_mov16 i k t p
    refine congrArg (fun v => next { t with regs := t.regs.setRegOrZr (xr .W64 d) v }) ?_
    refine congr (congrArg _ (congr (congrArg _ (getZr t .W64 (.reg d))) ?_)) this
    rw [movShift_nat]
  | movn d i k =>
    refine (goes_zr (.reg d) (~~~(i.setWidth 64 <<< (16 * k.val))) t.status fun p next jmp => ?_).to
      (by simp [M.exec]; rfl)
    simp only [M.arm, Operation.interp, MachineData.setRegOrZr]
    exact congrArg (fun v => next { t with regs := t.regs.setRegOrZr (xr .W64 d) (~~~v) }) (goes_mov16 i k t p)
  | alu op w d n m =>
    refine (goes_zr (.reg d) (op.eval ((abs t).gw w n) ((abs t).gw w m)) t.status fun p next jmp => ?_).to rfl
    cases op
    case udiv =>
      simp only [M.arm, aluArm, Operation.interp, MachineData.setRegOrZr, getZr, Alu.eval]
      split
      · rename_i h; rw [beq_iff_eq] at h; rw [h]; simp
      · rfl
    all_goals
      simp only [M.arm, aluArm, Operation.interp, MachineData.setRegOrZr, getZr, plain_interp, Alu.eval]
    case mul => simp [AState.gw, AState.get]
    case lsrv => rfl
  | addlsl d n m k =>
    refine (goes_zr (.reg d) ((abs t).gw .W64 n + (abs t).gw .W64 m <<< k.val) t.status fun p next jmp => ?_).to
      (by simp [M.exec, gw64]; rfl)
    have : (nat64 k.val).toInt.toNat = k.val := by
      match k with
      | 0 | 1 | 2 | 3 => rfl
    simp only [M.arm, Operation.interp, MachineData.setRegOrZr, getZr, ShiftRegExpr.interp, this]
  | addi d n i hi =>
    refine (goes_sp d ((abs t).gw .W64 (.reg n) + shImm i hi) fun p next jmp => ?_).to
      (by simp [M.exec, gw64]; rfl)
    have := imm_interp (w := .W64) i hi t p
    simp only [M.arm, Operation.interp, MachineData.setRegOrSp, getSp, this, BitVec.setWidth_eq]
  | subi d n i hi =>
    refine (goes_sp d ((abs t).gw .W64 (.reg n) - shImm i hi) fun p next jmp => ?_).to
      (by simp [M.exec, gw64]; rfl)
    have := imm_interp (w := .W64) i hi t p
    simp only [M.arm, Operation.interp, MachineData.setRegOrSp, getSp, this, BitVec.setWidth_eq]
  | adds w d n m =>
    refine (goes_zr d ((abs t).gw w n + (abs t).gw w m) _ fun p next jmp => ?_).to rfl
    simp only [M.arm, Operation.interp, MachineData.setRegOrZr, getZr, plain_interp]
  | subs w d n m =>
    refine (goes_zr d ((abs t).gw w n - (abs t).gw w m) _ fun p next jmp => ?_).to rfl
    simp only [M.arm, Operation.interp, MachineData.setRegOrZr, getZr, plain_interp]
  | ands w d n m =>
    refine (goes_zr d ((abs t).gw w n &&& (abs t).gw w m) _ fun p next jmp => ?_).to rfl
    simp only [M.arm, Operation.interp, MachineData.setRegOrZr, getZr, plain_interp, StatusFlags.from_result]
    rfl
  | subsi w d n i =>
    refine (goes_zr d ((abs t).gw w (.reg n) - i.setWidth w.bits) _ fun p next jmp => ?_).to rfl
    have := imm_interp (w := w) i false t p
    have h : (shImm i false).setWidth w.bits = i.setWidth w.bits := by cases w <;> simp [shImm]
    simp only [M.arm, Operation.interp, MachineData.setRegOrZr, getSp, this, h]
  | adcs w d n m =>
    refine (goes_zr d ((abs t).gw w n + (abs t).gw w m + BitVec.ofNat w.bits t.status.c.toNat)
      (adcFlags ((abs t).gw w n) ((abs t).gw w m) t.status.c) fun p next jmp => ?_).to rfl
    simp only [M.arm, Operation.interp, MachineData.setRegOrZr, getZr]
    rw [← adc_flags]
  | sbcs w d n m =>
    refine (goes_zr d ((abs t).gw w n - (abs t).gw w m - BitVec.ofNat w.bits (!t.status.c).toNat)
      (sbcFlags ((abs t).gw w n) ((abs t).gw w m) t.status.c) fun p next jmp => ?_).to rfl
    simp only [M.arm, Operation.interp, MachineData.setRegOrZr, getZr]
    rw [← sbc_flags]
  | msub w d n m b =>
    refine (goes_zr (.reg d) ((abs t).gw w b - (abs t).gw w n * (abs t).gw w m) t.status fun p next jmp => ?_).to rfl
    simp only [M.arm, Operation.interp, MachineData.setRegOrZr, getZr]
  | clz w d n =>
    refine (goes_zr (.reg d) ((abs t).gw w n).clz t.status fun p next jmp => ?_).to rfl
    simp only [M.arm, Operation.interp, MachineData.setRegOrZr, getZr]
  | csel w d n m cc =>
    refine (goes_zr (.reg d) (if cc.interp t.status then (abs t).gw w n else (abs t).gw w m) t.status
      fun p next jmp => ?_).to rfl
    simp only [M.arm, Operation.interp, MachineData.setRegOrZr, getZr]
  | csetn d cc =>
    refine (goes_zr (.reg d) (if cc.interp t.status then 0#64 else 1#64) t.status fun p next jmp => ?_).to
      (by simp [M.exec]; rfl)
    simp only [M.arm, Operation.interp, MachineData.setRegOrZr, getZr]
    split <;> rfl
  | nop => exact fun p next jmp => ⟨t, by simp only [M.arm, Operation.interp], rfl, rfl⟩
  | adrp d l =>
    refine (goes_zr (.reg d) ((A l).toBitVec &&& ~~~0xfff#64) t.status fun p next jmp => ?_).to
      (by simp [M.exec]; rfl)
    simp only [M.arm, Operation.interp, MachineData.setRegOrZr, ConstExpr.interp!, hA l rfl]
    simp
  | addlo d n l =>
    refine (goes_sp d ((abs t).gw .W64 (.reg n) + ((A l).toBitVec &&& 0xfff#64)) fun p next jmp => ?_).to
      (by simp [M.exec, gw64]; rfl)
    simp only [M.arm, Operation.interp, MachineData.setRegOrSp, getSp, ExtOrImmReg.interp, ConstExpr.interp!, hA l rfl]
    exact congrArg (fun v => next { t with regs := t.regs.setRegOrSp (spr .W64 d) ((abs t).gw .W64 (.reg n) + v) })
      (lo12_val _)
  | umulh d n m =>
    refine (goes_zr (.reg d) (BitVec.ofNat 64 ((((abs t).gw .W64 n).toNat * ((abs t).gw .W64 m).toNat) / 2 ^ 64)) t.status
      fun p next jmp => ?_).to (by simp [M.exec, gw64]; rfl)
    simp only [M.arm, Operation.interp, MachineData.setRegOrZr, getZr]
    exact congrArg (fun v => next { t with regs := t.regs.setRegOrZr (xr .W64 d) v }) (umulh_val _ _)
  | rev w d n =>
    refine (goes_zr (.reg d) (revBytes w ((abs t).gw w n)) t.status fun p next jmp => ?_).to rfl
    simp only [M.arm, Operation.interp, MachineData.setRegOrZr, getZr]
    cases w
    · exact congrArg (fun v => next { t with regs := t.regs.setRegOrZr (xr .W32 d) v }) (rev32 _)
    · exact congrArg (fun v => next { t with regs := t.regs.setRegOrZr (xr .W64 d) v }) (rev64 _)
  | lsli w d n k =>
    refine (goes_zr (.reg d) ((abs t).gw w n <<< k.val) t.status fun p next jmp => ?_).to rfl
    simp only [M.arm, Operation.interp, MachineData.setRegOrZr, getZr]
    cases w
    · exact congrArg (fun v => next { t with regs := t.regs.setRegOrZr (xr .W32 d) v }) (ubfm_lsl32 _ _ k.isLt)
    · exact congrArg (fun v => next { t with regs := t.regs.setRegOrZr (xr .W64 d) v }) (ubfm_lsl64 _ _ k.isLt)
  | lsri w d n k =>
    refine (goes_zr (.reg d) ((abs t).gw w n >>> k.val) t.status fun p next jmp => ?_).to rfl
    simp only [M.arm, Operation.interp, MachineData.setRegOrZr, getZr]
    cases w
    · exact congrArg (fun v => next { t with regs := t.regs.setRegOrZr (xr .W32 d) v }) (ubfm_lsr32 _ _ k.isLt)
    · exact congrArg (fun v => next { t with regs := t.regs.setRegOrZr (xr .W64 d) v }) (ubfm_lsr64 _ _ k.isLt)
  | asri w d n k =>
    refine (goes_zr (.reg d) (((abs t).gw w n).sshiftRight k.val) t.status fun p next jmp => ?_).to rfl
    simp only [M.arm, Operation.interp, MachineData.setRegOrZr, getZr]
    cases w
    · exact congrArg (fun v => next { t with regs := t.regs.setRegOrZr (xr .W32 d) v }) (sbfm_asr32 _ _ k.isLt)
    · exact congrArg (fun v => next { t with regs := t.regs.setRegOrZr (xr .W64 d) v }) (sbfm_asr64 _ _ k.isLt)
  | uxt d n half =>
    refine (goes_zr (.reg d) ((abs t).gw .W32 n &&& (lowBits half).setWidth 32) t.status fun p next jmp => ?_).to
      (by
        simp only [M.exec, AState.setz, AState.flags]
        refine congrArg _ ?_
        simp only [AState.gw]
        cases half <;> simp only [lowBits, Bool.false_eq_true, if_true, if_false] <;>
        · show ((((abs t).get n).setWidth 32 &&& _ : BitVec 32)).setWidth 64 = _
          bits)
    simp only [M.arm, Operation.interp, MachineData.setRegOrZr, getZr]
    exact congrArg (fun v => next { t with regs := t.regs.setRegOrZr (xr .W32 d) v }) (ubfm_low _ half)
  | sxtw d n =>
    refine (goes_zr (.reg d) ((((abs t).gw .W64 n).setWidth 32).signExtend 64) t.status fun p next jmp => ?_).to
      (by simp [M.exec, gw64]; rfl)
    simp only [M.arm, Operation.interp, MachineData.setRegOrZr, getZr]
    exact congrArg (fun v => next { t with regs := t.regs.setRegOrZr (xr .W64 d) v }) (sbfm_sxtw _)
  | bfi d n half =>
    refine (goes_zr (.reg d) (((abs t).gw .W64 (.reg d) &&& ~~~lowBits half) ||| ((abs t).gw .W64 n &&& lowBits half))
      t.status fun p next jmp => ?_).to (by simp [M.exec, gw64]; rfl)
    simp only [M.arm, Operation.interp, MachineData.setRegOrZr, getZr]
    exact congrArg (fun v => next { t with regs := t.regs.setRegOrZr (xr .W64 d) v }) (bfm_low _ _ half)
  | ld | st | push | pop => cases hm

theorem addr_scaled (b : BitVec 64) (i : BitVec 12) (w : MemWidth) :
    BitVec.ofInt 64 (b.toInt + (nat64 (i.toNat * w.bytes)).toInt) = b + BitVec.ofNat 64 (i.toNat * w.bytes) := by
  have hi := i.isLt
  have hw : w.bytes ≤ 8 := by cases w <;> decide
  have h : i.toNat * w.bytes < 2 ^ 63 := by
    have := Nat.mul_le_mul (Nat.le_of_lt hi) hw; omega
  rw [BitVec.ofInt_add, BitVec.ofInt_toInt, ofInt_nat64 _ _ h]

/-- The address of a load or a store. -/
theorem addr_off (t : AData) (b : XReg) (w : MemWidth) (o : Off) :
    BitVec.ofInt 64 ((t.regs.getRegOrSp (spr .W64 b)).signed + (o.bytes w).toInt) = (abs t).reg b + o.val w := by
  have h : t.regs.getRegOrSp (spr .W64 b) = (abs t).reg b := by rw [getSp]; exact gw64 (abs t) (.reg b)
  rw [h]
  cases o with
  | scaled i =>
    have hi := i.isLt
    have hw : w.bytes ≤ 8 := by cases w <;> decide
    have h : i.toNat * w.bytes < 2 ^ 63 := by
      have := Nat.mul_le_mul (Nat.le_of_lt hi) hw; omega
    simp only [Off.bytes, Off.val, BitVec.signed]
    rw [BitVec.ofInt_add, BitVec.ofInt_toInt, ofInt_nat64 _ _ h]
  | unscaled i =>
    simp only [Off.bytes, Off.val, BitVec.signed]
    have h1 := i.toInt_lt
    have h2 := i.le_toInt
    rw [BitVec.ofInt_add, BitVec.ofInt_toInt, Int64.toInt_ofInt_of_le (by simp at *; omega) (by simp at *; omega)]
    rfl

theorem load_ok {s : AData} {w : MemWidth} {ad ad' : BitVec 64} {ret : w.type → AData → Effects} {i : Int}
    {Rd Wr : Nat → Prop} {Ex : Std.Rco Int64 → Prop} {post : MachineState → Prop} (he : ad' = ad)
    (hb : BytesIn Rd ad (UInt64.ofNat w.bytes)) (hi : Mem.loadInt s.dmem ad w.bytes = some i)
    (h : AllP Rd Wr Ex post (ret (.ofInt _ i) s)) : AllP Rd Wr Ex post (s.load ad' w ret) := by
  subst he
  unfold MachineData.load
  rw [allP_read]
  refine ⟨hb, ?_⟩
  rw [hi]; exact h

theorem store_ok {t : AData} {w : MemWidth} {ad ad' : BitVec 64} {v : w.type} {ret : AData → Effects}
    {Rd Wr : Nat → Prop} {Ex : Std.Rco Int64 → Prop} {post : MachineState → Prop} (he : ad' = ad)
    (hb : BytesIn Wr ad (UInt64.ofNat w.bytes)) (hi : (Mem.loadInt t.dmem ad w.bytes).isSome)
    (h : AllP Rd Wr Ex post (ret { t with dmem := Mem.storeInt t.dmem ad w.bytes v.toInt })) :
    AllP Rd Wr Ex post (t.store ad' v ret) := by
  subst he
  unfold MachineData.store
  rw [allP_write]
  refine ⟨hb, ?_⟩
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hi
  rw [hi]; exact h

theorem sound_ld {Rd Wr : Nat → Prop} (w d b o) (t : AData) (a : AState)
    (h : (M.ld w d b o).Step A Rd Wr (abs t) a) : ∃ t', abs t' = a ∧ Runs Rd Wr (M.ld w d b o).arm t t' := by
  obtain ⟨hb, i, hi, rfl⟩ := h
  refine ⟨upd t _, abs_upd t _, fun p next jmp Ex post hp hn => ⟨hp, ?_⟩⟩
  have ha := addr_off t b w o
  have key (w' : RegWidth) (v : BitVec w'.bits) (hv : v.setWidth 64 = (BitVec.ofInt w.bits i).setWidth 64) :
      AllP Rd Wr Ex post (next { t with regs := t.regs.setRegOrZr (xr w' d) v }) := by
    rw [eq_upd (t := t) (s := { t with regs := t.regs.setRegOrZr (xr w' d) v }) (sp_setZr t.regs w' (.reg d) v),
      show abs { t with regs := t.regs.setRegOrZr (xr w' d) v } = _ from setZr t w' (.reg d) v, hv]
    exact hn
  cases o
  all_goals
    cases w
    all_goals
      simp only [M.arm, ldArm, Operation.interp, AddrOrLit.interpLoad, AddrExpr.interpLoad, AddrExpr.checkSPAlignment,
        AddrExpr.eval, UnscaledAddrExpr.interpLoad, UnscaledAddrExpr.checkSPAlignment, UnscaledAddrExpr.eval,
        ConstExpr.interp!, MachineData.setRegOrZr]
      refine load_ok ha hb hi ?_
    · exact key .W32 _ (by simp [BitVec.truncate_eq_setWidth])
    · exact key .W32 _ (by simp [BitVec.truncate_eq_setWidth])
    · exact key .W32 _ rfl
    · exact key .W64 _ rfl

theorem sound_st {Rd Wr : Nat → Prop} (w s b o) (t : AData) (a : AState)
    (h : (M.st w s b o).Step A Rd Wr (abs t) a) : ∃ t', abs t' = a ∧ Runs Rd Wr (M.st w s b o).arm t t' := by
  obtain ⟨hb, hi, rfl⟩ := h
  refine ⟨{ t with dmem := Mem.storeInt t.dmem ((abs t).reg b + o.val w) w.bytes (((abs t).get s).setWidth w.bits).toInt },
    rfl, fun p next jmp Ex post hp hn => ⟨hp, ?_⟩⟩
  have ha := addr_off t b w o
  have e32 := getZr t .W32 s
  have e64 := getZr t .W64 s
  cases o <;> cases w
  all_goals
    simp only [M.arm, stArm, Operation.interp, AddrExpr.interpStore, AddrExpr.checkSPAlignment,
      AddrExpr.eval, UnscaledAddrExpr.interpStore, UnscaledAddrExpr.checkSPAlignment, UnscaledAddrExpr.eval,
      ConstExpr.interp!]
    refine store_ok ha hb hi ?_
    first
    | rw [take_eq, e32]
    | rw [e32]
    | rw [e64]
    simpa [AState.gw] using hn

/-- **Kraken's semantics of an emitted instruction follows `M.Step`.** -/
theorem M.sound {Rd Wr : Nat → Prop} (m : M) (hA : ∀ l, m.lab = some l → label! l = A l) (t : AData) (a : AState)
    (h : m.Step A Rd Wr (abs t) a) : ∃ t', abs t' = a ∧ Runs Rd Wr m.arm t t' := by
  cases m
  case ld => exact sound_ld _ _ _ _ t a h
  case st => exact sound_st _ _ _ _ t a h
  case push s b =>
    obtain ⟨hb, hi, rfl⟩ := h
    refine ⟨upd t _, abs_upd t _, fun p next jmp Ex post hp hn => ⟨hp, ?_⟩⟩
    have ha : BitVec.ofInt 64 ((t.regs.getRegOrSp (spr .W64 b)).signed + (-8 : Int64).toInt) = (abs t).reg b - 8 := by
      rw [getSp, gw64, BitVec.signed, BitVec.ofInt_add, BitVec.ofInt_toInt, BitVec.sub_eq_add_neg]
      exact congrArg (_ + ·) (by decide)
    simp only [M.arm, Operation.interp, AddrExpr.interpStore, AddrExpr.checkSPAlignment, AddrExpr.eval,
      ConstExpr.interp!]
    refine store_ok (w := .W64) ha hb hi ?_
    have e64 : t.regs.getRegOrZr (zr .W64 s) = (abs t).get s := (getZr t .W64 s).trans (gw64 ..)
    refine cast (congrArg (fun x => AllP Rd Wr Ex post (next x)) ?_) hn
    refine upd_eq ?_ ?_
    · exact sp_setSp ..
    · rw [e64]
      refine (congrArg (fun x : AState => { x with mem := Mem.storeInt t.dmem ((abs t).reg b - 8) 8 ((abs t).get s).toInt })
        (setSp t .W64 b (BitVec.ofInt 64 ((t.regs.getRegOrSp (spr .W64 b)).signed + (-8 : Int64).toInt)))).trans ?_
      rw [ha]; simp; rfl
  case pop d b =>
    obtain ⟨hb, i, hi, rfl⟩ := h
    refine ⟨upd t _, abs_upd t _, fun p next jmp Ex post hp hn => ⟨hp, ?_⟩⟩
    have ha : BitVec.ofInt 64 (t.regs.getRegOrSp (spr .W64 b)).signed = (abs t).reg b := by
      rw [getSp, gw64, BitVec.signed, BitVec.ofInt_toInt]; rfl
    simp only [M.arm, Operation.interp, AddrOrLit.interpLoad, AddrExpr.interpLoad, AddrExpr.checkSPAlignment,
      AddrExpr.eval, ConstExpr.interp!, MachineData.setRegOrZr]
    refine load_ok (w := .W64) ha hb hi ?_
    have ha8 : BitVec.ofInt 64 ((t.regs.getRegOrSp (spr .W64 b)).signed + (8 : Int64).toInt) = (abs t).reg b + 8 := by
      rw [getSp, gw64, BitVec.signed, BitVec.ofInt_add, BitVec.ofInt_toInt]
      exact congrArg (_ + ·) (by decide)
    refine cast (congrArg (fun x => AllP Rd Wr Ex post (next x)) ?_) hn
    refine upd_eq ?_ ?_
    · exact (sp_setZr ..).trans (sp_setSp ..)
    · refine (setZr _ .W64 (.reg d) (BitVec.ofInt 64 i)).trans ?_
      refine (congrArg (fun x : AState => x.setz (.reg d) ((BitVec.ofInt 64 i).setWidth 64)) (setSp t .W64 b _)).trans ?_
      rw [ha8]; simp [AState.setz]
  all_goals
    subst h
    exact (goes_exec _ rfl hA t).runs

end

end X86Arm
