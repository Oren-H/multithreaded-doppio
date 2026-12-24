import ConLecheX86.F2.Prove.F7.LeafMarkProof

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F7.IotaB.LeafMarkProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

open ConLecheX86.Prove.F7.IotaB.Leaf
open ConLecheX86.F2.Prove.F7.IotaB.Leaf
open ConLecheX86.F2.Prove.F11 (KWalkCells)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc IsPlace Place keyP)
open ConLecheX86.F2.Prove.Walk.Wn.Key (SeenLE KeepA Same putK)

variable [XHost]

/-! ## The out: the pops, the return -/

omit [XHost] in
/-- `ArmMem` with the saved word and the return cell addressed from the stack pointer `r` of an arm. -/
theorem armMem_at {x : GoArgs} {R : SepProp} {ra : Int64} {t : MachineData} {b : Blk} {c : NumSt} {r : BitVec 64} (hr : r = t.regs.rsp.toBitVec - 8#64) :
    ArmMem x R ra t b c = (((r + 8#64) ↦₆₄ ra.toBitVec) ∗ (r ↦₆₄ t.regs.rbx.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗
      (GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec (t.regs.rsp.toBitVec - 16#64) c b ∗ R)) := by
  have e3 : r + 8#64 = t.regs.rsp.toBitVec := by subst hr; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e3, hr]; rfl

omit [XHost] in
/-- At the return: the saved word and the callee's return slot go back into the stack area. -/
theorem armMem_ret {x : GoArgs} {R : SepProp} {ra : Int64} {t : MachineData} {b : Blk} {c : NumSt} {m : DataMem} (hlo : x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat)
    (h : m ⊨ ArmMem x R ra t b c) :
    m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec t.regs.rsp.toBitVec c b ∗ R) := by
  unfold GoMem
  rw [ConLecheX86.Prove.Kept.Fresh.area_split16 hlo]
  unfold ArmMem GoMem at h
  have h' := Satisfies.mono (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _))) h
  xsep h'

theorem r_out {k : Nat} (hk : XInfixAt code k) (N : Nat) (x : GoArgs) (R : SepProp) (ra : Int64) (t : MachineData) (b' : Blk) (c' : NumSt) :
    (cuts3 N x R ra t).Region (MarkFin N x R ra t) (.out b' c') := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, hstatic, h8, hpost⟩ := hpre
  obtain ⟨hargs, hacc, hal, hg, hfvT⟩ := id hstatic
  obtain ⟨hdit, heN, hpre0, hlo, hmT, hr8, hc0⟩ := id hargs
  obtain ⟨hB, hS, hN, hWs, hSA⟩ := id hacc
  dsimp only [leafMarkC, MachineData.noMem] at hSA hlo
  have hlo16 : x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hRst : RdOK (t.regs.rsp.toBitVec - BitVec.ofNat 64 16) (16 + 8) := (hSA.guard (slack := 16) (by lia)).1
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hRst
  rw [armMem_at hsp]
  xrun hk
  xend
  have hm2 : m ⊨ ArmMem x R ra t b' c' := by rw [armMem_at hsp]; xsep hm
  exact go_ret b' c' (by show s.regs.rsp.toBitVec + 16#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf ⟨rfl, hbp, h12, h13, h14, h15⟩ hkept hpost h8 (armMem_ret hlo16 hm2)

end ConLecheX86.F2.Prove.F7.IotaB.LeafMarkProof
