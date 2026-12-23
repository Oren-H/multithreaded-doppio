import ConLecheX86.Prove.F11.Drv.CheckBlockPass

open Kraken.X64

set_option linter.unusedVariables false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
  ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Drv.Pass

open ConLecheX86.Prove.F11.Drv

variable [XHost]

/-- **What `ib_class_read` left, folded again** (`Dread.readOut` on `some`): its four RD cells, the bytes up to the
SLOT array, the array, the classes' u32 list and the bytes after it. -/
theorem readOut_fold (RD SA M RC q1 : BitVec 64) (rd : ClassRead)
    (hq : (RD + 32#64).toNat ≤ SA.toNat ∧ RC.toNat + 4 * rd.recCls.length ≤ q1.toNat ∧
      (Dread.motPosOf rd.slots).length < 2 ^ 32 ∧ ∀ c ∈ rd.recCls, c < 2 ^ 32) :
    ((RD ↦₃₂ BitVec.ofNat 32 rd.slots.length) ∗ ((RD + 4#64) ↦₃₂ BitVec.ofNat 32 (Dread.motPosOf rd.slots).length) ∗
        ((RD + 8#64) ↦₆₄ SA) ∗ ((RD + 16#64) ↦₆₄ RC)) ∗
      memRegion (RD + 32#64) (SA.toNat - (RD + 32#64).toNat) ∗ Dread.SlotsReg rd.slots SA M RC ∗
      IbList RC (G4T.MinorSlot.u32s rd.recCls) ∗
      memRegion (RC + BitVec.ofNat 64 (4 * rd.recCls.length))
        (q1.toNat - RC.toNat - 4 * rd.recCls.length) ⊢
    Dread.readOut RD (some rd) (RD + 32#64) q1 := by
  simp only [Dread.readOut, Dread.RdCells]
  refine entails_trans ?_ (sepExists_intro SA)
  refine entails_trans ?_ (sepExists_intro M)
  refine entails_trans ?_ (sepExists_intro RC)
  refine entails_trans ?_ (pure_intro hq)
  simp only [sepConj_assoc]
  exact entails_refl _

/-- **`cbcOutE E` folded again after the call**: `cbcOut_fold` at a given image `E`: the same parts and
facts, `E` a parameter of the conclusion instead of a witness. -/
theorem cbcOutE_fold (x : G4.P4.CbA) (rd : ClassRead) (ms : List TargetMajor) (s5 : MachineData)
    (rt rt' : BitVec 64) (RD q1 K q2 O : BitVec 64) (keys : List ClassKey) (kw : List (BitVec 64))
    (tms : List (List (BitVec 64))) (E : ConLecheX86.Prove.Env.EnvImg) (SA M RC : BitVec 64)
    (hp : s5.regs.rax.toBitVec = RD ∧ s5.regs.rdx.toBitVec = O ∧ rt.toNat ≤ RD.toNat ∧
      RD.toNat + 32 ≤ q1.toNat ∧ q1.toNat ≤ K.toNat ∧ K.toNat + 24 * keys.length ≤ q2.toNat ∧
      q2.toNat ≤ O.toNat ∧ keys.map (·.ind) = (ClassRead.classes rd.slots).map (·.ind) ∧
      keys.map (·.lvls) = (ClassRead.classes rd.slots).map (·.lvls) ∧
      keys.map (·.ds.length) = (ClassRead.classes rd.slots).map (·.ds.length) ∧
      G4.P4.KeysOK keys kw ∧ tms.length = keys.length ∧ ms.length = keys.length ∧
      O.toNat + 64 * keys.length ≤ rt'.toNat)
    (hq : (RD + 32#64).toNat ≤ SA.toNat ∧ RC.toNat + 4 * rd.recCls.length ≤ q1.toNat ∧
      (Dread.motPosOf rd.slots).length < 2 ^ 32 ∧ ∀ c ∈ rd.recCls, c < 2 ^ 32) :
    (memRegion rt (RD.toNat - rt.toNat) ∗
      ((RD ↦₃₂ BitVec.ofNat 32 rd.slots.length) ∗
        ((RD + 4#64) ↦₃₂ BitVec.ofNat 32 (Dread.motPosOf rd.slots).length) ∗
        ((RD + 8#64) ↦₆₄ SA) ∗ ((RD + 16#64) ↦₆₄ RC)) ∗
      memRegion (RD + 32#64) (SA.toNat - (RD + 32#64).toNat) ∗ Dread.SlotsReg rd.slots SA M RC ∗
      IbList RC (G4T.MinorSlot.u32s rd.recCls) ∗
      memRegion (RC + BitVec.ofNat 64 (4 * rd.recCls.length)) (q1.toNat - RC.toNat - 4 * rd.recCls.length) ∗
      ((RD + 24#64) ↦₆₄ O) ∗ memRegion q1 (K.toNat - q1.toNat) ∗ (K ↦₆₄* kw) ∗
      G4.P4.keySegs kw keys (K + BitVec.ofNat 64 (24 * keys.length)) q2 ∗
      memRegion q2 (O.toNat - q2.toNat) ∗ X86WP.Heap.pointsToWords64 O tms.flatten ∗
      G4.P4.majSegs (G4.P4.CbA.mj x E K keys kw O) ms tms (O + BitVec.ofNat 64 (64 * keys.length)) rt') ⊢
    G4.P4.cbcOutE E x (rd, ms) s5 rt rt' := by
  simp only [G4.P4.cbcOutE]
  refine entails_trans ?_ (sepExists_intro RD)
  refine entails_trans ?_ (sepExists_intro q1)
  refine entails_trans ?_ (sepExists_intro K)
  refine entails_trans ?_ (sepExists_intro q2)
  refine entails_trans ?_ (sepExists_intro O)
  refine entails_trans ?_ (sepExists_intro keys)
  refine entails_trans ?_ (sepExists_intro kw)
  refine entails_trans ?_ (sepExists_intro tms)
  refine entails_trans ?_ (pure_intro hp)
  refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_left (readOut_fold RD SA M RC q1 rd hq)))
  simp only [sepConj_assoc]
  exact entails_refl _

end ConLecheX86.Prove.F11.Drv.Pass
