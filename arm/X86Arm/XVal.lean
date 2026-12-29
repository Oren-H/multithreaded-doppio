import X86Arm.Translate
import X86Arm.Access

/-!
# Operands of x86-64 instructions as values

Kraken describes an operand by what happens after it was read. For the operand forms that the translator accepts, these
theorems split that into a condition (the access lies where it may, the memory is there) and a value. The value does not
depend on where the instruction lies: `A` gives the addresses of the labels that the program may use as addresses.
-/

namespace X86Arm

open Kraken (Labels label!)
open Kraken.X64

abbrev XData := Kraken.X64.MachineData

/-- All instructions have 64-bit addresses. -/
@[reducible] def addr64 : AddressSize := ⟨.W64⟩
attribute [local instance] addr64

theorem xget_set (s : Reg64s) (d r : Reg64) (v : BitVec 64) :
    (s.set64 d v).get64 r = if r = d then v else s.get64 r := by
  cases d <;> cases r <;> rfl

theorem gpr_inj {r q : Reg64} : gpr r = gpr q ↔ r = q := by
  cases r <;> cases q <;> decide

/-! ## Addresses -/

/-- The address that an operand names. -/
def ea (A : String → Int64) (s : Reg64s) (a : AddrExpr) : BitVec 64 :=
  (match a.base with | some (.reg b) => s.get64 b | _ => 0) +
  (match a.idx with | some ⟨i, c⟩ => s.get64 i * BitVec.ofNat 64 c.bytes | none => 0) +
  (match a.disp with | .int64 d => d.toBitVec | .sub (.label l) _ => (A l).toBitVec | _ => 0)

/-- The address forms that the translator accepts. -/
def AddrOk (lab : String → Bool) (a : AddrExpr) : Prop := ∃ t r, addrBase lab t a = some r

variable {A : String → Int64} {lab : String → Bool}

/-- `L` gives the labels in `lab` the addresses `A`. -/
def Agree (A : String → Int64) (lab : String → Bool) (_ : Labels) : Prop := ∀ l, lab l = true → label! l = A l

theorem ofInt_mul_nat (x : BitVec 64) (n : Nat) : BitVec.ofInt 64 (x.toInt * n) = x * BitVec.ofNat 64 n := by
  rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_natCast]

theorem ofInt_int64 (d : Int64) : BitVec.ofInt 64 d.toInt = d.toBitVec := by
  rw [← Int64.toInt_toBitVec, BitVec.ofInt_toInt]

theorem ea_eq [L : Labels] (hL : Agree A lab L) {a : AddrExpr} (ha : AddrOk lab a) (s : Reg64s) (p : Std.Rco Int64) :
    (a.interp s p).zeroExtend 64 = ea A s a := by
  obtain ⟨t, r, h⟩ := ha
  have h64 (x : BitVec 64) : (x.toAddressSize : BitVec 64).signed = x.toInt := by
    show (x.extractLsb' 0 64).toInt = x.toInt
    rw [BitVec.extractLsb'_eq_self]
  unfold addrBase at h
  split at h
  · simp only [AddrExpr.interp, ea, ConstExpr.interp!, h64]
    show (BitVec.ofInt 64 _).setWidth 64 = _
    rw [BitVec.setWidth_eq, BitVec.ofInt_add, BitVec.ofInt_add, BitVec.ofInt_toInt, ofInt_int64]
    rfl
  · simp only [AddrExpr.interp, ea, ConstExpr.interp!, h64]
    show (BitVec.ofInt 64 _).setWidth 64 = _
    rw [BitVec.setWidth_eq, BitVec.ofInt_add, BitVec.ofInt_add, BitVec.ofInt_toInt, ofInt_int64, ofInt_mul_nat]
  · simp only [AddrExpr.interp, ea, ConstExpr.interp!, h64]
    show (BitVec.ofInt 64 _).setWidth 64 = _
    rw [BitVec.setWidth_eq, BitVec.ofInt_add, BitVec.ofInt_add, ofInt_int64, ofInt_mul_nat]
    rfl
  · split at h
    · rename_i l hl
      simp only [AddrExpr.interp, ea, ConstExpr.interp!, hL l hl]
      show (BitVec.ofInt 64 _).setWidth 64 = _
      rw [BitVec.setWidth_eq, BitVec.ofInt_add, BitVec.ofInt_add, ofInt_int64, ofInt_int64]
      simp
      bv_omega
    · cases h
  · cases h

/-! ## Operands -/

/-- The value in memory, 0 where there is none. -/
def memVal (m : DataMem) (ad : BitVec 64) (w : Width) : w.type := .ofInt _ ((Mem.loadInt m ad w.bytes).getD 0)

/-- The translator accepts this operand. -/
def RmOk (lab : String → Bool) {w : Width} : RegOrMem w → Prop
  | .reg _ => True
  | .mem a => AddrOk lab a

/-- The operand can be read. -/
def RmRd (A : String → Int64) (Rd : Nat → Prop) (s : XData) {w : Width} : RegOrMem w → Prop
  | .reg _ => True
  | .mem a => BytesIn Rd (ea A s.regs a) (UInt64.ofNat w.bytes) ∧ (Mem.loadInt s.dmem (ea A s.regs a) w.bytes).isSome

/-- The operand can be written. -/
def RmWr (A : String → Int64) (Wr : Nat → Prop) (s : XData) {w : Width} : RegOrMem w → Prop
  | .reg _ => True
  | .mem a => BytesIn Wr (ea A s.regs a) (UInt64.ofNat w.bytes) ∧ (Mem.loadInt s.dmem (ea A s.regs a) w.bytes).isSome

/-- Its value. -/
def rmVal (A : String → Int64) (s : XData) {w : Width} : RegOrMem w → w.type
  | .reg r => s.regs.get r
  | .mem a => memVal s.dmem (ea A s.regs a) w

/-- The state after a write to it. -/
def rmSet (A : String → Int64) (s : XData) {w : Width} (d : RegOrMem w) (v : w.type) : XData :=
  match d with
  | .reg r => s.setReg r v
  | .mem a => { s with dmem := Mem.storeInt s.dmem (ea A s.regs a) w.bytes v.toInt }

def OpOk (lab : String → Bool) {w : Width} : Operand w → Prop
  | .regOrMem o => RmOk lab o
  | .imm (.int64 _) => True
  | .imm _ => False

def OpRd (A : String → Int64) (Rd : Nat → Prop) (s : XData) {w : Width} : Operand w → Prop
  | .regOrMem o => RmRd A Rd s o
  | .imm _ => True

def opVal (A : String → Int64) (s : XData) {w : Width} : Operand w → w.type
  | .regOrMem o => rmVal A s o
  | .imm (.int64 v) => v.toBitVec.setWidth w.bits
  | .imm _ => 0

variable {Rd Wr : Nat → Prop} {Ex : Std.Rco Int64 → Prop} {post : MachineState → Prop}

theorem allP_load (s : XData) (ad : BitVec 64) (w : Width) (ret : w.type → XData → Effects) :
    AllP Rd Wr Ex post (s.load ad w ret) ↔
      (BytesIn Rd ad (UInt64.ofNat w.bytes) ∧ (Mem.loadInt s.dmem ad w.bytes).isSome) ∧
        AllP Rd Wr Ex post (ret (memVal s.dmem ad w) s) := by
  unfold MachineData.load memVal
  rw [allP_read]
  cases h : Mem.loadInt s.dmem ad w.bytes with
  | none => simp [nonmem_load, AllP]
  | some i => simp

theorem allP_store (s : XData) (ad : BitVec 64) {w : Width} (v : w.type) (ret : XData → Effects) :
    AllP Rd Wr Ex post (s.store ad v ret) ↔
      (BytesIn Wr ad (UInt64.ofNat w.bytes) ∧ (Mem.loadInt s.dmem ad w.bytes).isSome) ∧
        AllP Rd Wr Ex post (ret { s with dmem := Mem.storeInt s.dmem ad w.bytes v.toInt }) := by
  unfold MachineData.store
  rw [allP_write]
  cases h : Mem.loadInt s.dmem ad w.bytes with
  | none => simp [nonmem_store, AllP]
  | some i => simp

theorem allP_rm [L : Labels] (hL : Agree A lab L) {w : Width} {o : RegOrMem w} (ho : RmOk lab o) (s : XData)
    (p : Std.Rco Int64) (ret : w.type → XData → Effects) :
    AllP Rd Wr Ex post (o.interp s p ret) ↔ RmRd A Rd s o ∧ AllP Rd Wr Ex post (ret (rmVal A s o) s) := by
  cases o with
  | reg r => simp [RegOrMem.interp, RmRd, rmVal]
  | mem a => simp only [RegOrMem.interp, RmRd, rmVal, ea_eq hL ho, allP_load]

theorem allP_set [L : Labels] (hL : Agree A lab L) {w : Width} {o : RegOrMem w} (ho : RmOk lab o) (s : XData)
    (v : w.type) (p : Std.Rco Int64) (ret : XData → Effects) :
    AllP Rd Wr Ex post (s.set o v p ret) ↔ RmWr A Wr s o ∧ AllP Rd Wr Ex post (ret (rmSet A s o v)) := by
  cases o with
  | reg r => simp [MachineData.set, RmWr, rmSet]
  | mem a => simp only [MachineData.set, RmWr, rmSet, ea_eq hL ho, allP_store]

theorem allP_op [L : Labels] (hL : Agree A lab L) {w : Width} {o : Operand w} (ho : OpOk lab o) (s : XData)
    (p : Std.Rco Int64) (ret : w.type → XData → Effects) :
    AllP Rd Wr Ex post (o.interp s p ret) ↔ OpRd A Rd s o ∧ AllP Rd Wr Ex post (ret (opVal A s o) s) := by
  match o, ho with
  | .regOrMem o, ho => exact allP_rm hL ho s p ret
  | .imm (.int64 v), _ => simp [Operand.interp, OpRd, opVal, ConstExpr.interp!]

@[simp] theorem rmVal_status (s : XData) (f : StatusFlags) {w : Width} (o : RegOrMem w) :
    rmVal A { s with status := f } o = rmVal A s o := by cases o <;> rfl

@[simp] theorem rmWr_status (s : XData) (f : StatusFlags) {w : Width} (o : RegOrMem w) :
    RmWr A Wr { s with status := f } o ↔ RmWr A Wr s o := by cases o <;> rfl

end X86Arm
