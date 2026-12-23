module

public import X86WP.Core

open Kraken.X64

@[expose] public section

set_option linter.unusedSimpArgs false

open Std Std.ExtHashMap
open Kraken.Stack (Owned)

namespace X86WP

/-! ## Register parts -/

theorem get_low64 (regs : Reg64s) (r : Reg64) : regs.get (.low r .W64) = regs.get64 r := by
  simp [Reg64s.get, BitVec.take, BitVec.drop, Reg.base, Reg.offset]

theorem get64_rax (R : Reg64s) : R.get64 .rax = R.rax.toBitVec := rfl
theorem get64_rbx (R : Reg64s) : R.get64 .rbx = R.rbx.toBitVec := rfl
theorem get64_rcx (R : Reg64s) : R.get64 .rcx = R.rcx.toBitVec := rfl
theorem get64_rdx (R : Reg64s) : R.get64 .rdx = R.rdx.toBitVec := rfl
theorem get64_rsi (R : Reg64s) : R.get64 .rsi = R.rsi.toBitVec := rfl
theorem get64_rdi (R : Reg64s) : R.get64 .rdi = R.rdi.toBitVec := rfl
theorem get64_rsp (R : Reg64s) : R.get64 .rsp = R.rsp.toBitVec := rfl
theorem get64_rbp (R : Reg64s) : R.get64 .rbp = R.rbp.toBitVec := rfl
theorem get64_r8 (R : Reg64s) : R.get64 .r8 = R.r8.toBitVec := rfl
theorem get64_r9 (R : Reg64s) : R.get64 .r9 = R.r9.toBitVec := rfl
theorem get64_r10 (R : Reg64s) : R.get64 .r10 = R.r10.toBitVec := rfl
theorem get64_r11 (R : Reg64s) : R.get64 .r11 = R.r11.toBitVec := rfl
theorem get64_r12 (R : Reg64s) : R.get64 .r12 = R.r12.toBitVec := rfl
theorem get64_r13 (R : Reg64s) : R.get64 .r13 = R.r13.toBitVec := rfl
theorem get64_r14 (R : Reg64s) : R.get64 .r14 = R.r14.toBitVec := rfl
theorem get64_r15 (R : Reg64s) : R.get64 .r15 = R.r15.toBitVec := rfl

theorem set64_rax (R : Reg64s) (v : BitVec 64) : R.set64 .rax v = { R with rax := UInt64.ofBitVec v } := rfl
theorem set64_rbx (R : Reg64s) (v : BitVec 64) : R.set64 .rbx v = { R with rbx := UInt64.ofBitVec v } := rfl
theorem set64_rcx (R : Reg64s) (v : BitVec 64) : R.set64 .rcx v = { R with rcx := UInt64.ofBitVec v } := rfl
theorem set64_rdx (R : Reg64s) (v : BitVec 64) : R.set64 .rdx v = { R with rdx := UInt64.ofBitVec v } := rfl
theorem set64_rsi (R : Reg64s) (v : BitVec 64) : R.set64 .rsi v = { R with rsi := UInt64.ofBitVec v } := rfl
theorem set64_rdi (R : Reg64s) (v : BitVec 64) : R.set64 .rdi v = { R with rdi := UInt64.ofBitVec v } := rfl
theorem set64_rsp (R : Reg64s) (v : BitVec 64) : R.set64 .rsp v = { R with rsp := UInt64.ofBitVec v } := rfl
theorem set64_rbp (R : Reg64s) (v : BitVec 64) : R.set64 .rbp v = { R with rbp := UInt64.ofBitVec v } := rfl
theorem set64_r8 (R : Reg64s) (v : BitVec 64) : R.set64 .r8 v = { R with r8 := UInt64.ofBitVec v } := rfl
theorem set64_r9 (R : Reg64s) (v : BitVec 64) : R.set64 .r9 v = { R with r9 := UInt64.ofBitVec v } := rfl
theorem set64_r10 (R : Reg64s) (v : BitVec 64) : R.set64 .r10 v = { R with r10 := UInt64.ofBitVec v } := rfl
theorem set64_r11 (R : Reg64s) (v : BitVec 64) : R.set64 .r11 v = { R with r11 := UInt64.ofBitVec v } := rfl
theorem set64_r12 (R : Reg64s) (v : BitVec 64) : R.set64 .r12 v = { R with r12 := UInt64.ofBitVec v } := rfl
theorem set64_r13 (R : Reg64s) (v : BitVec 64) : R.set64 .r13 v = { R with r13 := UInt64.ofBitVec v } := rfl
theorem set64_r14 (R : Reg64s) (v : BitVec 64) : R.set64 .r14 v = { R with r14 := UInt64.ofBitVec v } := rfl
theorem set64_r15 (R : Reg64s) (v : BitVec 64) : R.set64 .r15 v = { R with r15 := UInt64.ofBitVec v } := rfl

theorem set_low64 (regs : Reg64s) (r : Reg64) (v : BitVec 64) : regs.set (.low r .W64) v = regs.set64 r v := by
  simp only [Reg64s.set]

theorem set_low32 (regs : Reg64s) (r : Reg64) (v : BitVec 32) :
    regs.set (.low r .W32) v = regs.set64 r (v.zeroExtend _) := by
  simp only [Reg64s.set]

theorem get_low32 (regs : Reg64s) (r : Reg64) :
    regs.get (.low r .W32) = (regs.get64 r).setWidth 32 := by
  apply BitVec.eq_of_toNat_eq; simp [Reg64s.get, BitVec.take, BitVec.drop, Reg.base, Reg.offset]

theorem get_low16 (regs : Reg64s) (r : Reg64) :
    regs.get (.low r .W16) = (regs.get64 r).setWidth 16 := by
  apply BitVec.eq_of_toNat_eq; simp [Reg64s.get, BitVec.take, BitVec.drop, Reg.base, Reg.offset]

theorem get_low8 (regs : Reg64s) (r : Reg64) :
    regs.get (.low r .W8) = (regs.get64 r).setWidth 8 := by
  apply BitVec.eq_of_toNat_eq; simp [Reg64s.get, BitVec.take, BitVec.drop, Reg.base, Reg.offset]

/-! ## Addresses -/

/-- The operand address `a` evaluates to `ea` at the 64-bit address size, at every instruction position. -/
def AddrEq [Kraken.Labels] (regs : Reg64s) (a : AddrExpr) (ea : BitVec 64) : Prop :=
  ∀ p, (@AddrExpr.interp _ ⟨.W64⟩ a regs p).zeroExtend 64 = ea

namespace AddrEq
variable [Kraken.Labels]

theorem base_disp {regs : Reg64s} {r : Reg64} {d : Int64} :
    AddrEq regs ⟨some (.reg r), none, .int64 d⟩ (regs.get64 r + d.toBitVec) := by
  intro p
  simp only [AddrExpr.interp, BitVec.toAddressSize, BitVec.take, ConstExpr.interp!, BitVec.signed,
    Width.bits, Int.add_zero, Int.zero_add, BitVec.extractLsb'_eq_self, BitVec.setWidth_eq]
  rw [BitVec.ofInt_add]; simp only [BitVec.ofInt_toInt, Int64.toInt]

theorem base_idx_disp {regs : Reg64s} {r i : Reg64} {sc : Width} {d : Int64} :
    AddrEq regs ⟨some (.reg r), some ⟨i, sc⟩, .int64 d⟩
      (regs.get64 r + regs.get64 i * BitVec.ofNat 64 sc.bytes + d.toBitVec) := by
  intro p
  simp only [AddrExpr.interp, BitVec.toAddressSize, BitVec.take, ConstExpr.interp!, BitVec.signed,
    Width.bits, Int.add_zero, Int.zero_add, BitVec.extractLsb'_eq_self, BitVec.setWidth_eq]
  rw [BitVec.ofInt_add, BitVec.ofInt_add, BitVec.ofInt_mul]
  simp only [BitVec.ofInt_toInt, Int64.toInt, BitVec.ofInt_natCast]

theorem idx_disp {regs : Reg64s} {i : Reg64} {sc : Width} {d : Int64} :
    AddrEq regs ⟨none, some ⟨i, sc⟩, .int64 d⟩
      (regs.get64 i * BitVec.ofNat 64 sc.bytes + d.toBitVec) := by
  intro p
  simp only [AddrExpr.interp, BitVec.toAddressSize, BitVec.take, ConstExpr.interp!, BitVec.signed,
    Width.bits, Int.add_zero, Int.zero_add, BitVec.extractLsb'_eq_self, BitVec.setWidth_eq]
  rw [BitVec.ofInt_add, BitVec.ofInt_mul]
  simp only [BitVec.ofInt_toInt, Int64.toInt, BitVec.ofInt_natCast]

/-- `l(%rip)`: Kraken's parser makes the displacement `l - .` (the label minus the next instruction). -/
theorem rip_label {regs : Reg64s} {l : String} :
    AddrEq regs ⟨some .rip, none, .sub (.label l) .after_current_instruction⟩
      (Kraken.Labels.label! l).toBitVec := by
  intro p
  simp only [AddrExpr.interp, BitVec.toAddressSize, BitVec.take, ConstExpr.interp!, BitVec.signed,
    Width.bits, Int.add_zero, Int.zero_add, BitVec.extractLsb'_eq_self, BitVec.setWidth_eq]
  rw [BitVec.ofInt_add]; simp only [BitVec.ofInt_toInt, Int64.toInt, Int64.toBitVec_sub]
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

/-- `l+c(%rip)`. -/
theorem rip_label_add {regs : Reg64s} {l : String} {c : Int64} :
    AddrEq regs ⟨some .rip, none, .sub (.add (.label l) (.int64 c)) .after_current_instruction⟩
      ((Kraken.Labels.label! l).toBitVec + c.toBitVec) := by
  intro p
  simp only [AddrExpr.interp, BitVec.toAddressSize, BitVec.take, ConstExpr.interp!, BitVec.signed,
    Width.bits, Int.add_zero, Int.zero_add, BitVec.extractLsb'_eq_self, BitVec.setWidth_eq]
  rw [BitVec.ofInt_add]
  simp only [BitVec.ofInt_toInt, Int64.toInt, Int64.toBitVec_sub, Int64.toBitVec_add]
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

end AddrEq

variable [XHost]

/-! ## Reads -/

namespace RdM

theorem reg64 {asz : Width} {s : MachineData} {M : DataMem → Prop} {r : Reg64} :
    RdM asz s M (.reg (.low r .W64)) (s.regs.get64 r) := by
  intro m _ p ret post hk
  simp only [RegOrMem.interp]
  rw [get_low64]; exact hk

theorem reg32 {asz : Width} {s : MachineData} {M : DataMem → Prop} {r : Reg64} :
    RdM asz s M (.reg (.low r .W32)) ((s.regs.get64 r).setWidth 32) := by
  intro m _ p ret post hk
  simp only [RegOrMem.interp]
  rw [get_low32]; exact hk

theorem reg16 {asz : Width} {s : MachineData} {M : DataMem → Prop} {r : Reg64} :
    RdM asz s M (.reg (.low r .W16)) ((s.regs.get64 r).setWidth 16) := by
  intro m _ p ret post hk
  simp only [RegOrMem.interp]
  rw [get_low16]; exact hk

theorem reg8 {asz : Width} {s : MachineData} {M : DataMem → Prop} {r : Reg64} :
    RdM asz s M (.reg (.low r .W8)) ((s.regs.get64 r).setWidth 8) := by
  intro m _ p ret post hk
  simp only [RegOrMem.interp]
  rw [get_low8]; exact hk

/-- A memory read at the effective address. -/
theorem mem {w : Width} {s : MachineData} {M : DataMem → Prop} {a : AddrExpr} {ea : BitVec 64}
    {v : w.type} (ha : AddrEq s.regs a ea) (hM : MemRd M ea w v) (hr : RdOK ea w.bytes) :
    RdM .W64 s M (.mem a) v := by
  intro m hm p ret post hk
  simp only [RegOrMem.interp]
  have hea : (@AddrExpr.interp _ ⟨.W64⟩ a ({ s with dmem := m } : MachineData).regs p).zeroExtend 64
      = ea := ha p
  rw [hea]
  obtain ⟨i, hi, hv⟩ := hM m hm
  unfold MachineData.load
  refine Kraken.Effects.AllC_require_read (by cases w <;> decide) hr ?_
  simp only [hi]
  rw [hv]; exact hk

end RdM

namespace OpRdM

theorem rm {asz w : Width} {s : MachineData} {M : DataMem → Prop} {o : RegOrMem w} {v : w.type}
    (h : RdM asz s M o v) : OpRdM asz s M (.regOrMem o) v := OpRdM.of_rm h

/-- An immediate: Kraken truncates the 64-bit constant to the operand width. -/
theorem imm {asz w : Width} {s : MachineData} {M : DataMem → Prop} {i : Int64} :
    OpRdM asz s M (.imm (.int64 i)) (i.toBitVec.setWidth w.bits) := by
  intro m _ p ret post hk
  simp only [Operand.interp, ConstExpr.interp!, BitVec.truncate]
  exact hk

end OpRdM

/-! ## Writes -/

namespace WrM

theorem reg64 {asz : Width} {s : MachineData} {M : DataMem → Prop} {r : Reg64} {v : BitVec 64} :
    WrM asz s M (.reg (.low r .W64)) v { s with regs := s.regs.set64 r v } M := by
  intro m hm st p ret post hk
  simp only [MachineData.set, MachineData.setReg, Reg64s.set]
  exact hk m hm

theorem reg32 {asz : Width} {s : MachineData} {M : DataMem → Prop} {r : Reg64} {v : BitVec 32} :
    WrM asz s M (.reg (.low r .W32)) v { s with regs := s.regs.set64 r (v.zeroExtend 64) } M := by
  intro m hm st p ret post hk
  simp only [MachineData.set, MachineData.setReg, Reg64s.set]
  exact hk m hm

theorem reg16 {asz : Width} {s : MachineData} {M : DataMem → Prop} {r : Reg64} {v : BitVec 16} :
    WrM asz s M (.reg (.low r .W16)) v
      { s with regs := s.regs.set64 r ((s.regs.get64 r).replaceLow v) } M := by
  intro m hm st p ret post hk
  simp only [MachineData.set, MachineData.setReg, Reg64s.set]
  exact hk m hm

theorem reg8 {asz : Width} {s : MachineData} {M : DataMem → Prop} {r : Reg64} {v : BitVec 8} :
    WrM asz s M (.reg (.low r .W8)) v
      { s with regs := s.regs.set64 r ((s.regs.get64 r).replaceLow v) } M := by
  intro m hm st p ret post hk
  simp only [MachineData.set, MachineData.setReg, Reg64s.set]
  exact hk m hm

/-- A memory write at the effective address. -/
theorem mem {w : Width} {s : MachineData} {M : DataMem → Prop} {a : AddrExpr} {ea : BitVec 64}
    {v : w.type} {M' : DataMem → Prop} (ha : AddrEq s.regs a ea) (hM : MemWr M ea w v M')
    (hw : WrOK ea w.bytes) :
    WrM .W64 s M (.mem a) v s M' := by
  intro m hm st p ret post hk
  simp only [MachineData.set]
  have hea : (@AddrExpr.interp _ ⟨.W64⟩ a ({ s with dmem := m, status := st } : MachineData).regs
      p).zeroExtend 64 = ea := ha p
  rw [hea]
  obtain ⟨hsome, hM'⟩ := hM m hm
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome
  unfold MachineData.store
  refine Kraken.Effects.AllC_require_write (by cases w <;> decide) hw ?_
  simp only [hi]
  exact hk _ hM'

end WrM

/-! ## Memory assertions -/

end X86WP
