import ConLecheX86.F2.Prove.F11.FvAtBBase
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.RfvBC
import ConLecheX86.F2.Prove.F11.RfvBCode
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.FvAtMBase

open Kraken.X64

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)
namespace ConLecheX86.F2.Prove.F11.RfvB.FvAtM

open ConLecheX86.F2.Prove.F11.Replace (fvAt_canon fvAt_key)
open ConLecheX86.F2.Prove.F11.Rfv.FvAtM (CanonCells KeyCells any_of canon_close canon_open getElem?_of_map key_close key_open wpS_open3)

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rfv

open ConLecheX86.F2.Prove.F11.RfvBCode
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace
variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_key {k : Nat} (hk : XInfixAt fvCode k) (V : Tables2) (dm dd : Nat) (x : RA V) (R : SepProp)
    (ra : Int64) (t : MachineData) (ds holes : List Handle) (hF : x.F = .keyMap ds holes) :
    (cuts V dm dd x R ra t).Region ((fvAtC V dm dd).Outcome dd x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hdi, ⟨hent, hi32⟩, hacc, hstk, hd64⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hsA, hvA, hr56, hw532, hr928, hwA⟩ := hacc
  refine wpS_open3 (rc_open hF (key_open _ ds holes)) fun w hw => ?_
  obtain ⟨a1, a2, a3, a4, dv, hv⟩ := w
  have hw' := hw
  obtain ⟨h2, h4, hrd, hd1, hd2, hh1, hh2⟩ := hw
  dsimp only at h2 h4 hd1 hd2 hh1 hh2
  simp only [KeyCells]
  rw [← h14, ← h15, ← hbx]
  rw [← hbx] at hrd
  have hret := StackOK.ret hstk hd64
  simp only [WalkCells]
  have hl5 : [1#64, a1, a2, a3, a4].length = 5 := rfl
  have hlv : ConLecheX86.Prove.F11.Replace.FvMap.atLevel x.F t.regs.r12.toBitVec.toNat = .keyMap ds holes := by rw [hF]; rfl
  have hva : V.acc t.regs.r14.toBitVec x.vi := by rw [← h14]; exact hvA
  have hdl : dv.length = ds.length := by rw [← hd1, List.length_map]
  have hhl : hv.length = holes.length := by rw [← hh1, List.length_map]
  have hcl := rc_close (S := t.regs.r14.toBitVec) (B := t.regs.r15.toBitVec) (img := x.img) (vi := x.vi)
    (ws := x.ws) hF (key_close hw')
  have hsav : Kraken.X64.SysV.SavedRegs t s := ⟨hbx, hbp, h12, h13, h14, h15⟩
  clear hw'
  xrun hk
  · xend
    exact fv_exh (dm := dm) (dd := dd) h14 h15 hdf hkept (any_of (by xent) hm)
  ·
    rename_i hlt
    have e1 : [1#64, a1, a2, a3, a4].getD 1 0#64 = a1 := rfl
    have e2 : [1#64, a1, a2, a3, a4].getD 2 0#64 = a2 := rfl
    simp only [e1, e2] at hlt ⊢
    have hj : s.regs.rdi.toBitVec.toNat < dv.length := by
      simp only [BitVec.ult, decide_eq_true_eq] at hlt; lia
    rw [words32RO_splitB a1 s.regs.rdi.toBitVec dv hj]
    xrun hk
    xend
    rw [← words32RO_splitB a1 s.regs.rdi.toBitVec dv hj, h14, h15, hbx, hsp] at hm
    refine fv_ret hd64 (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsav hkept
      (o := ds[t.regs.rdi.toBitVec.toNat]?) (st' := x.st) ?_ ?_ (rafter_same hent hva)
      (Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hcl))) hm)
    · have c : t.regs.rdi.toBitVec.toNat < ds.length := by rw [← hdi]; lia
      simp only [hlv, fvAt_key, nestKeyMap, c, ↓reduceIte]
    · show (BitVec.setWidth 64 (dv.getD s.regs.rdi.toBitVec.toNat 0#32)).toNat = _
      rw [← hdi, getElem?_of_map hd1 hj]
      simp only [optH, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by have := (dv.getD s.regs.rdi.toBitVec.toNat 0#32).isLt; lia)
  ·
    rename_i hge hlt
    have e2 : [1#64, a1, a2, a3, a4].getD 2 0#64 = a2 := rfl
    have e3 : [1#64, a1, a2, a3, a4].getD 3 0#64 = a3 := rfl
    have e4 : [1#64, a1, a2, a3, a4].getD 4 0#64 = a4 := rfl
    simp only [e2, e3, e4] at hge hlt ⊢
    have hge' : a2.toNat ≤ s.regs.rdi.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hge; exact hge
    have hsub : (s.regs.rdi.toBitVec - a2).toNat = s.regs.rdi.toBitVec.toNat - a2.toNat := by
      rw [BitVec.toNat_sub]; lia
    have hj : (s.regs.rdi.toBitVec - a2).toNat < hv.length := by
      simp only [BitVec.ult, decide_eq_true_eq] at hlt; lia
    rw [words32RO_splitB a3 (s.regs.rdi.toBitVec - a2) hv hj]
    xrun hk
    xend
    rw [← words32RO_splitB a3 (s.regs.rdi.toBitVec - a2) hv hj, h14, h15, hbx, hsp] at hm
    refine fv_ret hd64 (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsav hkept
      (o := holes[t.regs.rdi.toBitVec.toNat - ds.length]?) (st' := x.st) ?_ ?_ (rafter_same hent hva)
      (Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hcl))) hm)
    · have c : ¬ t.regs.rdi.toBitVec.toNat < ds.length := by rw [← hdi]; lia
      simp only [hlv, fvAt_key, nestKeyMap, c, ↓reduceIte]
    · show (BitVec.setWidth 64 (hv.getD (s.regs.rdi.toBitVec - a2).toNat 0#32)).toNat = _
      rw [← hdi, ← h2, ← hsub, getElem?_of_map hh1 hj]
      simp only [optH, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by have := (hv.getD (s.regs.rdi.toBitVec - a2).toNat 0#32).isLt; lia)
  ·
    rename_i hge hge2 _
    have e2 : [1#64, a1, a2, a3, a4].getD 2 0#64 = a2 := rfl
    have e4 : [1#64, a1, a2, a3, a4].getD 4 0#64 = a4 := rfl
    simp only [e2, e4] at hge hge2 ⊢
    have hge' : a2.toNat ≤ s.regs.rdi.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hge; exact hge
    have hsub : (s.regs.rdi.toBitVec - a2).toNat = s.regs.rdi.toBitVec.toNat - a2.toNat := by
      rw [BitVec.toNat_sub]; lia
    have hj : hv.length ≤ (s.regs.rdi.toBitVec - a2).toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hge2; lia
    xend
    rw [h14, h15, hbx, hsp] at hm
    refine fv_ret hd64 (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsav hkept
      (o := none) (st' := x.st) ?_ rfl (rafter_same hent hva)
      (Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hcl))) hm)
    have c : ¬ t.regs.rdi.toBitVec.toNat < ds.length := by rw [← hdi]; lia
    have c2 : holes.length ≤ t.regs.rdi.toBitVec.toNat - ds.length := by rw [← hdi]; lia
    simp only [hlv, fvAt_key, nestKeyMap, c, ↓reduceIte, List.getElem?_eq_none c2]

set_option maxHeartbeats 4000000 in
theorem r_canon {k : Nat} (hk : XInfixAt fvCode k) (V : Tables2) (dm dd : Nat) (x : RA V) (R : SepProp)
    (ra : Int64) (t : MachineData) (pfvs : List Handle) (hF : x.F = .canon pfvs) :
    (cuts V dm dd x R ra t).Region ((fvAtC V dm dd).Outcome dd x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hdi, ⟨hent, hi32⟩, hacc, hstk, hd64⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hsA, hvA, hr56, hw532, hr928, hwA⟩ := hacc
  refine wpS_open3 (rc_open hF (canon_open _ pfvs)) fun w hw => ?_
  obtain ⟨a1, a2, a3, a4, pv⟩ := w
  have hw' := hw
  obtain ⟨h2, hrd, hp1, hp2⟩ := hw
  dsimp only at h2 hp1 hp2
  simp only [CanonCells]
  rw [← h14, ← h15, ← hbx]
  rw [← hbx] at hrd
  have hret := StackOK.ret hstk hd64
  simp only [WalkCells]
  have hl5 : [3#64, a1, a2, a3, a4].length = 5 := rfl
  have hlv : ConLecheX86.Prove.F11.Replace.FvMap.atLevel x.F t.regs.r12.toBitVec.toNat = .canon pfvs := by rw [hF]; rfl
  have hva : V.acc t.regs.r14.toBitVec x.vi := by rw [← h14]; exact hvA
  have hpl : pv.length = pfvs.length := by rw [← hp1, List.length_map]
  have hcl := rc_close (S := t.regs.r14.toBitVec) (B := t.regs.r15.toBitVec) (img := x.img) (vi := x.vi)
    (ws := x.ws) hF (canon_close hw')
  have hsav : Kraken.X64.SysV.SavedRegs t s := ⟨hbx, hbp, h12, h13, h14, h15⟩
  clear hw'
  xrun hk
  all_goals first | (exfalso; simp (config := {decide := true}) only [List.getD_cons_zero] at *; done) | skip
  · xend
    exact fv_exh (dm := dm) (dd := dd) h14 h15 hdf hkept (any_of (by xent) hm)
  ·
    rename_i hlt
    have e1 : [3#64, a1, a2, a3, a4].getD 1 0#64 = a1 := rfl
    have e2 : [3#64, a1, a2, a3, a4].getD 2 0#64 = a2 := rfl
    simp only [e1, e2] at hlt ⊢
    have hj : s.regs.rdi.toBitVec.toNat < pv.length := by
      simp only [BitVec.ult, decide_eq_true_eq] at hlt; lia
    rw [words32RO_splitB a1 s.regs.rdi.toBitVec pv hj]
    xrun hk
    xend
    rw [← words32RO_splitB a1 s.regs.rdi.toBitVec pv hj, h14, h15, hbx, hsp] at hm
    refine fv_ret hd64 (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsav hkept
      (o := pfvs[t.regs.rdi.toBitVec.toNat]?) (st' := x.st) ?_ ?_ (rafter_same hent hva)
      (Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hcl))) hm)
    · rw [hlv, fvAt_canon]
    · show (BitVec.setWidth 64 (pv.getD s.regs.rdi.toBitVec.toNat 0#32)).toNat = _
      rw [← hdi, getElem?_of_map hp1 hj]
      simp only [optH, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by have := (pv.getD s.regs.rdi.toBitVec.toNat 0#32).isLt; lia)
  ·
    rename_i hge _
    have e2 : [3#64, a1, a2, a3, a4].getD 2 0#64 = a2 := rfl
    simp only [e2] at hge ⊢
    have hge' : pfvs.length ≤ t.regs.rdi.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hge; rw [← hdi]; lia
    xend
    rw [h14, h15, hbx, hsp] at hm
    refine fv_ret hd64 (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsav hkept
      (o := none) (st' := x.st) ?_ rfl (rafter_same hent hva)
      (Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hcl))) hm)
    rw [hlv, fvAt_canon, List.getElem?_eq_none hge']

end ConLecheX86.F2.Prove.F11.RfvB.FvAtM
