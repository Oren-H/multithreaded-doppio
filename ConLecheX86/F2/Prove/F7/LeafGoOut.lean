import ConLecheX86.F2.Prove.F7.LeafGoProof
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc Place IsPlace oWn wnWords wnSlots keyP)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Same SeenLE KeepA ParS putK Has)
open ConLecheX86.F2.Prove.F11 (KWalkCells)

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F7.IotaB.LeafGoProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

open ConLecheX86.Prove.F7.IotaB.Leaf
open ConLecheX86.F2.Prove.F7.IotaB.Leaf

variable [XHost]

/-! ## The out: the pops, the return -/

omit [XHost] in
/-- `ArmMem` with the saved word and the return cell addressed from the stack pointer `r` of an arm. -/
theorem armMem_at {x : GoArgs} {R : SepProp} {ra : Int64} {t : MachineData} {b : Blk} {c : NumSt}
    {r : BitVec 64} (hr : r = t.regs.rsp.toBitVec - 8#64) :
    ArmMem x R ra t b c = (((r + 8#64) ↦₆₄ ra.toBitVec) ∗ (r ↦₆₄ t.regs.rbx.toBitVec) ∗
      memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗
      (GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec (t.regs.rsp.toBitVec - 16#64) c b ∗ R)) := by
  have e3 : r + 8#64 = t.regs.rsp.toBitVec := by subst hr; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e3, hr]; rfl

omit [XHost] in
/-- At the return: the saved word and the callee's return slot go back into the stack area. -/
theorem armMem_ret {x : GoArgs} {R : SepProp} {ra : Int64} {t : MachineData} {b : Blk} {c : NumSt}
    {m : DataMem} (hlo : x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat) (h : m ⊨ ArmMem x R ra t b c) :
    m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec t.regs.rsp.toBitVec c b ∗ R) := by
  unfold GoMem
  rw [ConLecheX86.Prove.Kept.Fresh.area_split16 hlo]
  unfold ArmMem GoMem at h
  have h' := Satisfies.mono (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _))) h
  xsep h'

theorem r_out {k : Nat} (hk : XInfixAt code k) (N : Nat) (x : GoArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (b' : Blk) (c' : NumSt) :
    (cuts2 N x R ra t).Region (GoFin N x R ra t) (.out b' c') := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, hstatic, hpost⟩ := hpre
  obtain ⟨hargs, hacc, hal, hg, hfvT⟩ := id hstatic
  obtain ⟨hdit, heN, ⟨himg, hdec, hbok, hok, hN1, hseen, hlim⟩, hQd, hlo32', hmd⟩ := id hargs
  obtain ⟨hB, hT4, hna, hWs, hWq, hSA⟩ := id hacc
  dsimp only [MachineData.noMem] at hSA
  have hlo32 : x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hRst : RdOK (t.regs.rsp.toBitVec - BitVec.ofNat 64 16) (16 + 8) := (hSA.guard (slack := 16) (by lia)).1
  have hr24 : t.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [hr24] at hRst
  rw [armMem_at hsp]
  xrun hk
  xend
  have hm2 : m ⊨ ArmMem x (FrQ x t R) ra t b' c' := by rw [armMem_at hsp]; xsep hm
  refine go_ret b' c' ?_ ?_ ?_ ?_ hpost (armMem_ret hlo32 hm2)
  · xnormt; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · xn hdf
  · exact ⟨by xnormt; rfl, by xn hbp, by xn h12, by xn h13, by xn h14, by xn h15⟩
  · exact ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩

end ConLecheX86.F2.Prove.F7.IotaB.LeafGoProof
