import ConLecheX86.Prove.F10.BiInit.Step
import ConLecheX86.Prove.F10.BiInit.Mem

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F10.BiInit

/-! ## The decode of a step word on the machine (the loop head's shifts and masks) -/

theorem dec_op (w : BitVec 64) : (BitVec.setWidth 32 (BitVec.setWidth 8 w)).toNat = (decStep w.toNat).op := by
  simp only [decStep, BitVec.toNat_setWidth]
  have := w.isLt
  lia

theorem dec_dst (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (w >>> 8)))).toNat = (decStep w.toNat).dst := by
  simp only [decStep, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := w.isLt
  lia

theorem dec_a (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 24) &&& 1048575#32)).toNat = (decStep w.toNat).a := by
  simp only [decStep, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat]
  rw [show (1048575 % 2 ^ 32 : Nat) = 2 ^ 20 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := w.isLt
  lia

theorem dec_b (w : BitVec 64) : (w >>> 44).toNat = (decStep w.toNat).b := by
  simp only [decStep, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := w.isLt
  lia

theorem dec_dst_lt (w : BitVec 64) (h : (BitVec.setWidth 32 (BitVec.setWidth 16 (w >>> 8))).ult 4096#32 = true) :
    (decStep w.toNat).dst < cBIH := by
  rw [← dec_dst]
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h ⊢
  show _ < 4096
  have := w.isLt
  lia

/-! ## The stack at the return: the frame's six words are one region again -/

theorem reg_cons {q : BitVec 64} {n : Nat} (hn : 8 + n ≤ 2 ^ 64) {P A : SepProp} (hP : P ⊢ memRegion q 8)
    (h : A ⊢ memRegion (q + 8#64) n) : P ∗ A ⊢ memRegion q (8 + n) := by
  rw [memRegion_split q 8 n hn]; exact sepConj_mono hP h

theorem stack_join (r a b c d : BitVec 64) :
    (memRegion (r - 8#64) 8 ∗ memRegion r 8 ∗ ((r + 8#64) ↦₆₄ a) ∗ ((r + 16#64) ↦₆₄ b) ∗
      ((r + 24#64) ↦₆₄ c) ∗ ((r + 32#64) ↦₆₄ d)) ⊢ memRegion (r - 8#64) 48 := by
  show _ ⊢ memRegion (r - 8#64) (8 + (8 + (8 + (8 + (8 + 8)))))
  refine reg_cons (by decide) (entails_refl _) ?_
  rw [show r - 8#64 + 8#64 = r by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  refine reg_cons (by decide) (entails_refl _) ?_
  refine reg_cons (by decide) (pointsTo64_memRegion _ _) ?_
  rw [show r + 8#64 + 8#64 = r + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  refine reg_cons (by decide) (pointsTo64_memRegion _ _) ?_
  rw [show r + 16#64 + 8#64 = r + 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  refine reg_cons (by decide) (pointsTo64_memRegion _ _) ?_
  rw [show r + 24#64 + 8#64 = r + 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  exact pointsTo64_memRegion _ _

theorem z32' : (0#32 : BitVec 32) = 0 := rfl

variable [XHost]

/-- The registers at an arm from the loop head's (the step word `w` at `r12 = k`). -/
theorem arm_regs {T : BiTabs} {x : Args T} {t s s' : MachineData} {k : Nat} (o : Arm)
    (hL : LoopRegs x t k s') (hkN : k < x.ws.length) (hr : s.regs.r12.toBitVec.toNat = k)
    (hd : (BitVec.setWidth 32 (BitVec.setWidth 16 (x.ws.getD s.regs.r12.toBitVec.toNat 0#64 >>> 8))).ult 4096#32 = true)
    (ho : BitVec.setWidth 32 (BitVec.setWidth 8 (x.ws.getD s.regs.r12.toBitVec.toNat 0#64)) = BitVec.ofNat 32 o.op)
    (hbp : s'.regs.rbp.toBitVec =
      BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (x.ws.getD s.regs.r12.toBitVec.toNat 0#64 >>> 8))))
    (hdi : s'.regs.rdi.toBitVec =
      BitVec.setWidth 64 (BitVec.setWidth 32 (x.ws.getD s.regs.r12.toBitVec.toNat 0#64 >>> 24) &&& 1048575#32))
    (hsi : s'.regs.rsi.toBitVec = x.ws.getD s.regs.r12.toBitVec.toNat 0#64 >>> 44) :
    ArmRegs x t o k s' := by
  rw [hr] at hd ho hbp hdi hsi
  have hop : (decStep (x.mws.getD k 0)).op = o.op := by
    rw [mws_getD hkN, ← dec_op, ho, BitVec.toNat_ofNat]
    cases o <;> rfl
  refine ⟨hL, hkN, hop, ?_, ?_, ?_, ?_⟩
  · rw [mws_getD hkN]; exact dec_dst_lt _ hd
  · simp only [rg]; rw [hbp, mws_getD hkN, dec_dst]
  · simp only [rg]; rw [hdi, mws_getD hkN, dec_a]
  · simp only [rg]; rw [hsi, mws_getD hkN, dec_b]

set_option hygiene false in
/-- The cut at an arm from the loop head's dispatch. -/
local macro "armcut " o:term : tactic => `(tactic| (
  xcut (.arm $o k c)
  · exact ⟨arm_regs $o ⟨hsp, hdf, hkept, h14, h15, hbx, h13, h12⟩ hkN hr12' (by assumption) (by assumption)
      rfl rfl rfl, hinv, hacc0, hal⟩
  · simp only [LoopMem, StackCells, BiCells, HCells, RoCells, stepsA, nstepsA, strlenA, strsA]
    rw [hbx] at hm
    xsep hm
  · omega))

end ConLecheX86.Prove.F10.BiInit
