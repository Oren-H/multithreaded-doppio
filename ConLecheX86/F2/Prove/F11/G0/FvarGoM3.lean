import ConLecheX86.F2.Prove.F11.G0.FvarGoMiss
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.G0.FvarGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0
open ConLecheX86.Prove.F11.G0.Fvar ConLecheX86.Prove.F11.G0.FvarGo

open ConLecheX86.F2.Prove.F11.G0.FvarRangeCode
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc Place IsPlace oWn wnWords wnSlots keyP nKey nRes numW wpS_nload)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Says Memo KLookRuns putK wpS_ask0 wpS_putK wpS_lookK)

variable [XHost]

omit [XHost] in
/-- **A 12-byte node's children as the text reads them**: units `h + 1`, `h + 2` (`FieldsOK2`), each a live
expression node at least 3 units below `h`; the range is the larger of theirs. -/
theorem kids3 {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) (hc : IsC3 v) :
    ∃ c1 c2 : Nat, us.getD (h + 1) 0#32 = BitVec.ofNat 32 c1 ∧ us.getD (h + 2) 0#32 = BitVec.ofNat 32 c2 ∧
      (st.viewE? c1).isSome ∧ (st.viewE? c2).isSome ∧ c1 + 3 ≤ h ∧ c2 + 3 ≤ h ∧
      fvP st h = max (fvP st c1) (fvP st c2) := by
  cases v
  case app f a =>
    obtain ⟨e1, e2, e3, e4⟩ := echild2 hwf.toWF hv (Or.inl rfl)
    have hf : FieldsOK2 us h (.e (.app f a)) := viewE_fields har hv
    exact ⟨f, a, hf.1, hf.2, e1, e2, e3, e4, fvP_app hwf.toWF hv⟩
  case lam f a =>
    obtain ⟨e1, e2, e3, e4⟩ := echild2 hwf.toWF hv (Or.inr (Or.inl rfl))
    have hf : FieldsOK2 us h (.e (.lam f a)) := viewE_fields har hv
    exact ⟨f, a, hf.1, hf.2, e1, e2, e3, e4, fvP_lam hwf.toWF hv⟩
  case forallE f a =>
    obtain ⟨e1, e2, e3, e4⟩ := echild2 hwf.toWF hv (Or.inr (Or.inr rfl))
    have hf : FieldsOK2 us h (.e (.forallE f a)) := viewE_fields har hv
    exact ⟨f, a, hf.1, hf.2, e1, e2, e3, e4, fvP_pi hwf.toWF hv⟩
  all_goals simp [IsC3] at hc

set_option maxHeartbeats 4000000 in
/-- **`ib_fvr_go__m3`'s region**: the two children of a 12-byte node, the larger range, on to the write. -/
theorem r_m3 {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (ih : Met n)
    (x : KWalk) (R : SepProp) (ra : Int64) (t : MachineData) (w : NumSt) (pl : Place) (v : NodeE) :
    (cuts (n + 1) x R ra t).Region (Fin (n + 1) x R ra t) (.m3 w pl v) := by
  xenter hk
  obtain ⟨hpr, hc3, hrcx, haf, hpl⟩ := hpre
  unfold Probe EntryOK at hpr
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, ⟨hal, hargs, hacc, hg⟩, hrR, hv, hcomp, hfv⟩ := hpr
  obtain ⟨hwf, har, hn, h32, hve, hwk⟩ := id hargs
  obtain ⟨hB, hS4, hNA, hSA⟩ := id hacc
  obtain ⟨hmm, hslack⟩ := id hwk
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h15] at hB
  have hals : s.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [hsp]; exact hal
  have hgs : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by rw [hsp]; exact hg
  have hSAs : StackArea x.lo s.regs.rsp.toBitVec := by rw [hsp]; exact hSA
  have hns : s.regs.rdi.toBitVec.toNat < n + 1 := by rw [hrdi]; exact hn
  have h32s : s.regs.rdi.toBitVec.toNat < 2 ^ 32 := by rw [hrdi]; exact h32
  have hlen := har.len
  have hvs : x.st.viewE? s.regs.rdi.toBitVec.toNat = some v := by rw [hrdi]; exact hv
  obtain ⟨hs1, hs2⟩ := viewE_span hwf har hvs
  have hw3 := units_e_ge v
  have hs2' : s.regs.rdi.toBitVec.toNat + (Node.e v).units ≤ x.ws.length := hs2
  have hix2 : s.regs.rdi.toBitVec.toNat + 2 < x.ws.length := by lia
  have hr8 := s.regs.rsp.toBitVec.isLt
  have hlo32 : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hWst : WrOK x.lo (s.regs.rsp.toBitVec.toNat + 8 - x.lo.toNat) := hSAs.2.2
  obtain ⟨c1, c2, hrd1, hrd2, hc1, hc2, hc13, hc23, hmax⟩ := kids3 hwf har hvs hc3
  simp only [EarlyMem]
  rw [← h15, ← hsp]
  rw [area_top4 x.lo s.regs.rsp.toBitVec hlo32]
  xrun hk
  rw [hrd1, sw_ofNat (by lia)]
  refine wpS_conseq (M' := Satisfies (CallMem (s.regs.rsp.toBitVec - 24#64) s.regs.r12.toBitVec
    s.regs.rbp.toBitVec s.regs.rcx.toBitVec s.regs.r15.toBitVec t.regs.r14.toBitVec x R ra w))
    (fun m hm => by rw [callMem_at]; xsep hm) ?_
  refine call_go ih (by xtgt) (hS := by xnormt; try rfl) (hdf := by fxs hdf) (hrdi := by xnormt; try rfl) (ht := by rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm)
          (htn := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia) (hlo := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
    (hB15 := by xnormt; try rfl) (hT14 := by xnormt; rw [h14])
    (h14 := by fxs h14) (h15 := by fxs h15)
    (hkept := ⟨by fxs hkept.1, by fxs hkept.2.1, by fxs hkept.2.2.1, by fxs hkept.2.2.2⟩)
    (hal := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
    (hSA := by
      rw [show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact hSAs.below (by lia))
    hwf har (by lia) (by lia) hc1 hwk haf hB hS4 hNA ?_
  intro σ1 w1 hwa1 hres1
  rw [callMem_at]
  xrun hk
  rw [hrd2, sw_ofNat (by lia)]
  refine wpS_conseq (M' := Satisfies (CallMem (s.regs.rsp.toBitVec - 24#64) s.regs.r12.toBitVec
    s.regs.rbp.toBitVec s.regs.rcx.toBitVec s.regs.r15.toBitVec t.regs.r14.toBitVec x R ra w1))
    (fun m hm => by rw [callMem_at]; xsep hm) ?_
  refine call_go ih (by xtgt) (hS := by xnormt; try rfl) (hdf := by fxr hdf) (hrdi := by xnormt; try rfl) (ht := by rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm)
          (htn := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia) (hlo := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
    (hB15 := by xnormt; try rfl) (hT14 := by xnormt; rw [h14])
    (h14 := by fxr h14) (h15 := by fxr h15)
    (hkept := ⟨by fxr hkept.1, by fxr hkept.2.1, by fxr hkept.2.2.1, by fxr hkept.2.2.2⟩)
    (hal := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
    (hSA := by
      rw [show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact hSAs.below (by lia))
    hwf har (by lia) (by lia) hc2 hwk hwa1 hB hS4 hNA ?_
  intro σ2 w2 hwa2 hres2
  rw [callMem_at]
  xrun hk
  fcutm (Cut.write (fvP x.st t.regs.rdi.toBitVec.toNat) w2 pl)
  · rw [cuts_pre_write]
    unfold Frame EntryOK
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨hal, hargs, hacc, hg⟩, hfv⟩, ?_, rfl, hwa2, hpl⟩
    · xnormt; rw [hsp]
    · xnormt; rw [hrdi]
    · fxr hbx
    · fxr h13
    · fxr h14
    · fxr h15
    · fxr hdf
    · refine ⟨?_, ?_, ?_, ?_⟩
      · fxr hkept.1
      · fxr hkept.2.1
      · fxr hkept.2.2.1
      · fxr hkept.2.2.2
    · xnormt
      rw [cmova_max, hres1, hres2, ← hrdi]
      exact hmax.symm
  · rw [cuts_mem_write, frameMem_call (r := s.regs.rsp.toBitVec - 24#64) (by rw [hsp]), callMem_at, ← hbp,
      ← h12, ← h15, ← hrcx]
    xsep hm
  · show 0 < 2
    decide

end ConLecheX86.F2.Prove.F11.G0.FvarGo
