import ConLecheX86.F2.Prove.Walk.WkOwnAt
import ConLecheX86.F2.Prove.Walk.KeyMemo
import ConLecheX86.F2.Prove.Walk.WkZero
import ConLecheX86.F2.Prove.F9.CrCompound
import ConLecheX86.F2.Prove.Walk.KeyLook
import ConLecheX86.F2.Prove.Walk.WkFullAsk
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp ConLecheX86.Prove.Walk
open ConLecheX86.Prove.Env
open ConLecheX86.F2.Prove.F9.CrCode
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc IsPlace Place keyP)
open ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.F9.Cr
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

theorem area_top24 {lo r : BitVec 64} (h : lo.toNat + 24 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - BitVec.ofNat 64 24) 24 ∗ memRegion lo ((r - BitVec.ofNat 64 24).toNat - lo.toNat) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 24) h]
  have e : (r - BitVec.ofNat 64 24).toNat = r.toNat - 24 := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e]

def LookRest (x : GArgs) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (StoreCells2 x.B x.S x.img ∗ EnvCells x.S x.e ∗ FuelCell x.S x.f ∗ LitCell x.S x.lr ∗
    (ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) x.hs) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗
    memRegion x.lo ((t.regs.rsp.toBitVec - BitVec.ofNat 64 24).toNat - x.lo.toNat)) ∗ R

theorem askRest_look {x : GArgs} {R : SepProp} {ra : Int64} {t : MachineData} (h : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat) :
    AskRest x R ra t = memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 24) 24 ∗ LookRest x R ra t := by
  unfold AskRest LookRest
  rw [area_top24 h]
  ac_rfl

variable [XHost]

set_option maxHeartbeats 1000000 in
theorem r_over {k : Nat} (hk : XInfixAt code k) (look : Wn.Key.KLookRuns) (ans : Handle → Option Bool) (x : GArgs) (R : SepProp)
    (ra : Int64) (t : MachineData) (v : NodeE) :
    (cuts ans x R ra t).Region (OutC ans x R ra t) (.over v) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hcp, hans, hkey, i, hi, hcx⟩ := hpre
  obtain ⟨hargsT, haccT, hal16, hlim, hretT⟩ := id hent
  obtain ⟨h14, h15, h12, hdi, hok, hrep, hve, hhs, hspec, hmo, hlo, hf64⟩ := id hargsT
  obtain ⟨hsacc, heacc, hrH, hrL, hwN, hsa⟩ := id haccT
  have hdiS : s.regs.rdi.toBitVec.toNat = x.h := by rw [hdiT]; exact hdi
  have h14S : s.regs.r14.toBitVec = x.S := by rw [hsaved.2.2.2.2.1]; exact h14
  have h15S : s.regs.r15.toBitVec = x.B := by rw [hsaved.2.2.2.2.2]; exact h15
  have hspS : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hh32 := live_lt hok hv
  have hlo24 : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hst : StackAt 16 (s.regs.rsp.toBitVec - 8#64) := by
    rw [hspS]
    exact StackArea.guard (slack := 16) (hsa.below (n := 8) (by omega)) (by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := t.regs.rsp.toBitVec.isLt; omega)
  rw [mem0_eq, askRest_look hlo24]
  refine wpS_label ?_
  refine Wn.Key.wpS_lookK look (Q := Wn.Key.Says (2 ^ 32) 65535 x.nst.num (CrP ans)) (N := x.nst.num) (k := keyP x.h 0 x.nst.num) (c := x.nst) (i := i) (F := LookRest x R ra t)
    hmo (Wn.keyP_of hh32 (Nat.zero_le _) hmo.pos hmo.ok.num).1 hkey hi hcx (by rw [h14S]; exact hsacc.state) (by rw [h14S]; exact hwN.2.2) hdf hst
    (by rw [hspS, h14S]; xent) ?_
  intro j hj s' w hmo' hmark hsp' hsv' hdf' hdi' _ hcase hm'
  have hmo2 : MOK ans { x.nst with wk := w } := hmo'
  have hn' : SameNum x.nst { x.nst with wk := w } := ⟨rfl, rfl, hmark⟩
  generalize ({ x.nst with wk := w } : NumSt) = c' at hmo2 hn' hm'
  have hfr : Fr0 t s' := by
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hsv'
    exact ⟨hsp'.trans hsp, ⟨g1.trans hsaved.1, g2.trans hsaved.2.1, g3.trans hsaved.2.2.1, g4.trans hsaved.2.2.2.1, g5.trans hsaved.2.2.2.2.1, g6.trans hsaved.2.2.2.2.2⟩,
      hdf', Kept.intro, hdi'.trans hdiT⟩
  have hspS' : s'.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp']; exact hspS
  have h15S' : s'.regs.r15.toBitVec = x.B := by rw [hsv'.2.2.2.2.2]; exact h15S
  have hdiS' : s'.regs.rdi.toBitVec.toNat = x.h := by rw [hdi']; exact hdiS
  have hret' : RdOK s'.regs.rsp.toBitVec 8 := by rw [hspS']; exact hretT
  have hh : s'.regs.rdi.toBitVec.toNat < x.img.us.length := by have h := rd_live2 hok hv; simp only [Handle] at *; omega
  have hwB : RdOK s'.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15S']; exact hsacc.2.1
  have hback : ∀ m : Mem 64, m ⊨ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 24) 24 ∗ (NumCells x.S c' ∗ LookRest x R ra t) → m ⊨ Mem0 x R ra t c' := by
    intro m hm
    rw [mem0_eq, askRest_look hlo24]
    xsep hm
  rw [hspS, h14S] at hm'
  unfold LookRest at hback hm'
  simp only [StoreCells2] at hback hm'
  rw [← h15S', ← hspS'] at hback hm'
  refine runs_of_wpS_cont (s := s') (m := s'.dmem) (M := Satisfies _) hj hm' ?_
  rcases hcase with ⟨r, hr, hr0, hs⟩ | ⟨h0, i', hi', hcx'⟩
  ·
    have hans1 : ans x.h = some true := MOK.at_key hs hh32
    have hne : ¬ BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by rw [hr]; intro h; exact hr0 (by bv_omega)
    xrun hk
    all_goals try (exact absurd ‹_› hne)
    xend
    exact cr_ret0 (b := true) (by show s'.regs.rsp.toBitVec + 8#64 = _; rw [hspS']) hfr.2.2.1 hfr.2.1 hfr.2.2.2.1 ⟨⟨hmo2, hn'⟩, Nat.le_refl _⟩ hans1 rfl (hback m (by xsep hm))
  ·
    have h14S' : s'.regs.r14.toBitVec = x.S := by rw [hsv'.2.2.2.2.1]; exact h14S
    xstep 2
    all_goals try (exfalso; have h : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by assumption
                   rw [h0] at h; exact absurd h (by decide))
    refine Wn.wpS_fullAt (S := x.S) (c := c') h14S' hsacc.state (by xent)
      (fun f => exit_runs fun m hm => Runs.done (Or.inl (Or.inr ⟨rfl, hfr.2.1.2.2.2.2.1, hfr.2.1.2.2.2.2.2, hfr.2.2.1, hfr.2.2.2.1,
        Satisfies.mono (mem0_wholeC ⟨hmo2, hn'⟩) (hback m (by xsep hm))⟩))) (fun f => ?_)
    xrun hk
    xcut (.miss v c')
    · exact ⟨hfr, hent, hv, hcp, hans, by show BitVec.setWidth 64 (x.img.us.getD s'.regs.rdi.toBitVec.toNat 0#32) = _; rw [hdiS'], ⟨i', hi', hcx'⟩, hmo2, hn'⟩
    · exact hback m (by xsep hm)

set_option maxHeartbeats 1000000 in
theorem r_over3 {k : Nat} (hk : XInfixAt code k) (look : Wn.Key.KLookRuns) (ans : Handle → Option Bool) (x : GArgs) (R : SepProp)
    (ra : Int64) (t : MachineData) (v : NodeE) :
    (cuts ans x R ra t).Region (OutC ans x R ra t) (.over3 v) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hcp, hans, hkey, i, hi, hcx⟩ := hpre
  obtain ⟨hargsT, haccT, hal16, hlim, hretT⟩ := id hent
  obtain ⟨h14, h15, h12, hdi, hok, hrep, hve, hhs, hspec, hmo, hlo, hf64⟩ := id hargsT
  obtain ⟨hsacc, heacc, hrH, hrL, hwN, hsa⟩ := id haccT
  have hdiS : s.regs.rdi.toBitVec.toNat = x.h := by rw [hdiT]; exact hdi
  have h14S : s.regs.r14.toBitVec = x.S := by rw [hsaved.2.2.2.2.1]; exact h14
  have h15S : s.regs.r15.toBitVec = x.B := by rw [hsaved.2.2.2.2.2]; exact h15
  have hspS : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hh32 := live_lt hok hv
  have hlo24 : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hst : StackAt 16 (s.regs.rsp.toBitVec - 8#64) := by
    rw [hspS]
    exact StackArea.guard (slack := 16) (hsa.below (n := 8) (by omega)) (by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := t.regs.rsp.toBitVec.isLt; omega)
  rw [mem0_eq, askRest_look hlo24]
  refine wpS_label ?_
  refine Wn.Key.wpS_lookK look (Q := Wn.Key.Says (2 ^ 32) 65535 x.nst.num (CrP ans)) (N := x.nst.num) (k := keyP x.h 0 x.nst.num) (c := x.nst) (i := i) (F := LookRest x R ra t)
    hmo (Wn.keyP_of hh32 (Nat.zero_le _) hmo.pos hmo.ok.num).1 hkey hi hcx (by rw [h14S]; exact hsacc.state) (by rw [h14S]; exact hwN.2.2) hdf hst
    (by rw [hspS, h14S]; xent) ?_
  intro j hj s' w hmo' hmark hsp' hsv' hdf' hdi' _ hcase hm'
  have hmo2 : MOK ans { x.nst with wk := w } := hmo'
  have hn' : SameNum x.nst { x.nst with wk := w } := ⟨rfl, rfl, hmark⟩
  generalize ({ x.nst with wk := w } : NumSt) = c' at hmo2 hn' hm'
  have hfr : Fr0 t s' := by
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hsv'
    exact ⟨hsp'.trans hsp, ⟨g1.trans hsaved.1, g2.trans hsaved.2.1, g3.trans hsaved.2.2.1, g4.trans hsaved.2.2.2.1, g5.trans hsaved.2.2.2.2.1, g6.trans hsaved.2.2.2.2.2⟩,
      hdf', Kept.intro, hdi'.trans hdiT⟩
  have hspS' : s'.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp']; exact hspS
  have h15S' : s'.regs.r15.toBitVec = x.B := by rw [hsv'.2.2.2.2.2]; exact h15S
  have hdiS' : s'.regs.rdi.toBitVec.toNat = x.h := by rw [hdi']; exact hdiS
  have hret' : RdOK s'.regs.rsp.toBitVec 8 := by rw [hspS']; exact hretT
  have hh : s'.regs.rdi.toBitVec.toNat < x.img.us.length := by have h := rd_live2 hok hv; simp only [Handle] at *; omega
  have hwB : RdOK s'.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15S']; exact hsacc.2.1
  have hback : ∀ m : Mem 64, m ⊨ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 24) 24 ∗ (NumCells x.S c' ∗ LookRest x R ra t) → m ⊨ Mem0 x R ra t c' := by
    intro m hm
    rw [mem0_eq, askRest_look hlo24]
    xsep hm
  rw [hspS, h14S] at hm'
  unfold LookRest at hback hm'
  simp only [StoreCells2] at hback hm'
  rw [← h15S', ← hspS'] at hback hm'
  refine runs_of_wpS_cont (s := s') (m := s'.dmem) (M := Satisfies _) hj hm' ?_
  rcases hcase with ⟨r, hr, hr0, hs⟩ | ⟨h0, i', hi', hcx'⟩
  ·
    have hans1 : ans x.h = some true := MOK.at_key hs hh32
    have hne : ¬ BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by rw [hr]; intro h; exact hr0 (by bv_omega)
    xrun hk
    all_goals try (exact absurd ‹_› hne)
    xend
    exact cr_ret0 (b := true) (by show s'.regs.rsp.toBitVec + 8#64 = _; rw [hspS']) hfr.2.2.1 hfr.2.1 hfr.2.2.2.1 ⟨⟨hmo2, hn'⟩, Nat.le_refl _⟩ hans1 rfl (hback m (by xsep hm))
  ·
    have h14S' : s'.regs.r14.toBitVec = x.S := by rw [hsv'.2.2.2.2.1]; exact h14S
    xstep 2
    all_goals try (exfalso; have h : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by assumption
                   rw [h0] at h; exact absurd h (by decide))
    refine Wn.wpS_fullAt (S := x.S) (c := c') h14S' hsacc.state (by xent)
      (fun f => exit_runs fun m hm => Runs.done (Or.inl (Or.inr ⟨rfl, hfr.2.1.2.2.2.2.1, hfr.2.1.2.2.2.2.2, hfr.2.2.1, hfr.2.2.2.1,
        Satisfies.mono (mem0_wholeC ⟨hmo2, hn'⟩) (hback m (by xsep hm))⟩))) (fun f => ?_)
    xrun hk
    xcut (.m3 v c')
    · exact ⟨hfr, hent, hv, hcp, hans, ⟨i', hi', hcx'⟩, hmo2, hn'⟩
    · exact hback m (by xsep hm)

end ConLecheX86.F2.Prove.F9.Cr
