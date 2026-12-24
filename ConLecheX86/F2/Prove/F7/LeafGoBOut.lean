import ConLecheX86.F2.Prove.F7.LeafGoBProof
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.LeafGuardBC
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F7.IotaB.LeafGoProofB
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

open ConLecheX86.Prove.F7.IotaB.Leaf
open ConLecheX86.F2.Prove.F7.IotaB.LeafB

variable [XHost]

/-! ## The out: the pops, the return -/

omit [XHost] in
/-- `ArmMem` with the saved word and the return cell addressed from the stack pointer `r` of an arm. -/
theorem armMem_at {x : GoArgs} {R : SepProp} {ra : Int64} {t : MachineData} {b : Blk} {ws : List (BitVec 64)}
    {r : BitVec 64} (hr : r = t.regs.rsp.toBitVec - 8#64) :
    ArmMem x R ra t b ws = (((r + 8#64) ↦₆₄ ra.toBitVec) ∗ (r ↦₆₄ t.regs.rbx.toBitVec) ∗
      memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗
      (GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec (t.regs.rsp.toBitVec - 16#64) ws b ∗ R)) := by
  have e3 : r + 8#64 = t.regs.rsp.toBitVec := by subst hr; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e3, hr]; rfl

omit [XHost] in
/-- At the return: the saved word and the callee's return slot go back into the stack area. -/
theorem armMem_ret {x : GoArgs} {R : SepProp} {ra : Int64} {t : MachineData} {b : Blk} {ws : List (BitVec 64)}
    {m : DataMem} (hlo : x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat) (h : m ⊨ ArmMem x R ra t b ws) :
    m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec t.regs.rsp.toBitVec ws b ∗ R) := by
  unfold GoMem
  rw [ConLecheX86.Prove.Kept.Fresh.area_split16 hlo]
  unfold ArmMem GoMem at h
  have h' := Satisfies.mono (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _))) h
  xsep h'

theorem r_out {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.LeafGuardBCode.code k) (N : Nat) (x : GoArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (b' : Blk) (ws' : List (BitVec 64)) :
    (cuts2 N x R ra t).Region ((leafGoC N).Outcome 0 x R ra t) (.out b' ws') := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, h10, h11, hdf, hkept⟩, hstatic, hpost⟩ := hpre
  obtain ⟨hargs, hacc, hal, hg, hfvT⟩ := id hstatic
  obtain ⟨hdit, heN, himg, hdec, hbok, hml, hwb, hst, hdead, hmemo, hlim, hr10, hr11, hmd⟩ := id hargs
  obtain ⟨hB, h56, h532, h928, hW, hWs, hSA⟩ := id hacc
  dsimp only [MachineData.noMem] at hSA
  have hlo32 : x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hRst : RdOK (t.regs.rsp.toBitVec - BitVec.ofNat 64 16) (16 + 8) := (hSA.guard (slack := 16) (by lia)).1
  have hr24 : t.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [hr24] at hRst
  rw [armMem_at hsp]
  xrun hk
  xend
  have hm2 : m ⊨ ArmMem x R ra t b' ws' := by rw [armMem_at hsp]; xsep hm
  refine go_ret b' ws' ?_ ?_ ?_ ?_ (by xn h10) (by xn h11) hpost (armMem_ret hlo32 hm2)
  · xnormt; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · xn hdf
  · exact ⟨by xnormt; rfl, by xn hbp, by xn h12, by xn h13, by xn h14, by xn h15⟩
  · exact ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩

end ConLecheX86.F2.Prove.F7.IotaB.LeafGoProofB
