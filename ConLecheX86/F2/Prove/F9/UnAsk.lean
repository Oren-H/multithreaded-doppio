import ConLecheX86.F2.Prove.F9.UnOut
import ConLecheX86.F2.Prove.F9.CrOver
import ConLecheX86.F2.Prove.Walk.KeyLook
import ConLecheX86.F2.Prove.Walk.WkFullAsk
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp ConLecheX86.Prove.Walk
open ConLecheX86.F2.Prove.F9.UwCode
open ConLecheX86.F2.Prove.F9.Uc (rd_live2)
open ConLecheX86.F2.Prove.F9.Cr (MOK SameNum CrP MOK.at_key area_top24)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc IsPlace Place keyP nKey)
open ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.F9.Un

theorem live_lt {x : NArgs} (hwf : x.st.WF2) (har : ArenaOK2 x.st x.us) {v : Node} (hv : x.st.node? x.h = some v) : (x.h : Nat) < 2 ^ 32 := by
  have h := rd_live2 hwf har hv
  simp only [Handle] at *; lia

def AskRest (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((X86WP.Heap.pointsToWords32 x.B x.us) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R

theorem mem0_eq (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) : Mem0 x R ra t c = NumCells x.S c ∗ AskRest x R ra t := by
  unfold Mem0 UnCells AskRest
  rw [memRegion_zero, emp_sepConj]
  generalize NumCells x.S c = N
  ac_rfl

def LookRest (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((X86WP.Heap.pointsToWords32 x.B x.us) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗
    memRegion x.lo ((t.regs.rsp.toBitVec - BitVec.ofNat 64 24).toNat - x.lo.toNat)) ∗ R

theorem askRest_look {x : NArgs} {R : SepProp} {ra : Int64} {t : MachineData} (h : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat) :
    AskRest x R ra t = memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 24) 24 ∗ LookRest x R ra t := by
  unfold AskRest LookRest
  rw [area_top24 h]
  ac_rfl

theorem aok_init {ans : Handle → Option Bool} {x : NArgs} (h : MOK ans x.nst) : AOK ans x x.nst := ⟨h, SameNum.refl _⟩

variable [XHost]

set_option maxHeartbeats 1000000 in
theorem r_compound {k : Nat} (hk : XInfixAt code_go k) (ans : Handle → Option Bool) (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (v : Node) :
    (cuts ans x R ra t).Region (Out ans x R ra t) (.compound v) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hcp, hrax⟩ := hpre
  obtain ⟨hargsT, haccT, hal16, hlim, hretT⟩ := id hent
  obtain ⟨h14, h15, hbp, h13, hdi, hmd, hwf, har, hve, hspec, hmo, hlo⟩ := id hargsT
  obtain ⟨hrB, hwS, hwN, hsa⟩ := id haccT
  have hdiS : s.regs.rdi.toBitVec.toNat = x.h := by rw [hdiT]; exact hdi
  have h14S : s.regs.r14.toBitVec = x.S := by rw [hsaved.2.2.2.2.1]; exact h14
  have hspS : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hh32 := live_lt hwf har hv
  have hret : RdOK s.regs.rsp.toBitVec 8 := by rw [hspS]; exact hretT
  have hrN : RdOK (x.S + 3640#64) 4 := RdOK.of_wr (hwS.sub 3640 4 (by decide))
  rw [mem0_eq]
  refine wpS_label ?_
  refine Wn.Key.wpS_ask0 (S := x.S) (c := x.nst) (e := x.h) (F := AskRest x R ra t) h14S hmo.ok hmo.pos hdiS hh32 hrN hwN.1 (Entails.refl _) fun j hj => ?_
  generalize hK : keyP x.h 0 x.nst.num = K
  generalize hY : (Place.own j).off = Y
  unfold AskRest
  rw [← hspS]
  xstep 1
  ·
    have hke : nKey x.nst.wn j = K := by first | assumption | exact BitVec.eq_of_toNat_eq (congrArg BitVec.toNat (by assumption))
    have hhit : ans x.h = some true := MOK.at_key (r := _) (hK ▸ hmo.hit hj hke) hh32
    xrun hk
    xend
    refine un_ret0 (c := x.nst) (b := true) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hspS]) hdf hsaved hkept (aok_init hmo) hhit rfl ?_
    rw [mem0_eq]
    unfold AskRest
    rw [← hspS]
    xsep hm
  xrun hk
  ·
    xcut (.over v)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hcp, hK.symm, .own j, hj, hY.symm⟩
    · rw [mem0_eq]
      unfold AskRest
      rw [← hspS]
      xsep hm
  ·
    xcut (.miss v x.nst)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hcp, hrax, ⟨.own j, hj, hY.symm⟩, aok_init hmo⟩
    · rw [mem0_eq]
      unfold AskRest
      rw [← hspS]
      xsep hm

set_option maxHeartbeats 1000000 in
theorem r_c3 {k : Nat} (hk : XInfixAt code_go k) (ans : Handle → Option Bool) (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (v : Node) :
    (cuts ans x R ra t).Region (Out ans x R ra t) (.c3 v) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hcp⟩ := hpre
  obtain ⟨hargsT, haccT, hal16, hlim, hretT⟩ := id hent
  obtain ⟨h14, h15, hbp, h13, hdi, hmd, hwf, har, hve, hspec, hmo, hlo⟩ := id hargsT
  obtain ⟨hrB, hwS, hwN, hsa⟩ := id haccT
  have hdiS : s.regs.rdi.toBitVec.toNat = x.h := by rw [hdiT]; exact hdi
  have h14S : s.regs.r14.toBitVec = x.S := by rw [hsaved.2.2.2.2.1]; exact h14
  have hspS : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hh32 := live_lt hwf har hv
  have hret : RdOK s.regs.rsp.toBitVec 8 := by rw [hspS]; exact hretT
  have hrN : RdOK (x.S + 3640#64) 4 := RdOK.of_wr (hwS.sub 3640 4 (by decide))
  rw [mem0_eq]
  refine wpS_label ?_
  refine Wn.Key.wpS_ask0 (S := x.S) (c := x.nst) (e := x.h) (F := AskRest x R ra t) h14S hmo.ok hmo.pos hdiS hh32 hrN hwN.1 (Entails.refl _) fun j hj => ?_
  generalize hK : keyP x.h 0 x.nst.num = K
  generalize hY : (Place.own j).off = Y
  unfold AskRest
  rw [← hspS]
  xstep 1
  ·
    have hke : nKey x.nst.wn j = K := by first | assumption | exact BitVec.eq_of_toNat_eq (congrArg BitVec.toNat (by assumption))
    have hhit : ans x.h = some true := MOK.at_key (r := _) (hK ▸ hmo.hit hj hke) hh32
    xrun hk
    xend
    refine un_ret0 (c := x.nst) (b := true) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hspS]) hdf hsaved hkept (aok_init hmo) hhit rfl ?_
    rw [mem0_eq]
    unfold AskRest
    rw [← hspS]
    xsep hm
  xrun hk
  ·
    xcut (.over3 v)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hcp, hK.symm, .own j, hj, hY.symm⟩
    · rw [mem0_eq]
      unfold AskRest
      rw [← hspS]
      xsep hm
  ·
    xcut (.m3 v x.nst)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hcp, ⟨.own j, hj, hY.symm⟩, aok_init hmo⟩
    · rw [mem0_eq]
      unfold AskRest
      rw [← hspS]
      xsep hm

set_option maxHeartbeats 1000000 in
theorem r_over {k : Nat} (hk : XInfixAt code_go k) (look : Wn.Key.KLookRuns) (ans : Handle → Option Bool) (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (v : Node) :
    (cuts ans x R ra t).Region (Out ans x R ra t) (.over v) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hcp, hkey, i, hi, hcx⟩ := hpre
  obtain ⟨hargsT, haccT, hal16, hlim, hretT⟩ := id hent
  obtain ⟨h14, h15, hbp, h13, hdi, hmd, hwf, har, hve, hspec, hmo, hlo⟩ := id hargsT
  obtain ⟨hrB, hwS, hwN, hsa⟩ := id haccT
  have hdiS : s.regs.rdi.toBitVec.toNat = x.h := by rw [hdiT]; exact hdi
  have h14S : s.regs.r14.toBitVec = x.S := by rw [hsaved.2.2.2.2.1]; exact h14
  have h15S : s.regs.r15.toBitVec = x.B := by rw [hsaved.2.2.2.2.2]; exact h15
  have hspS : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hh32 := live_lt hwf har hv
  have hlo24 : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hst : StackAt 16 (s.regs.rsp.toBitVec - 8#64) := by
    rw [hspS]
    exact StackArea.guard (slack := 16) (hsa.below (n := 8) (by lia)) (by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := t.regs.rsp.toBitVec.isLt; lia)
  rw [mem0_eq, askRest_look hlo24]
  refine wpS_label ?_
  refine Wn.Key.wpS_lookK look (Q := Wn.Key.Says (2 ^ 32) 65535 x.nst.num (CrP ans)) (N := x.nst.num) (k := keyP x.h 0 x.nst.num) (c := x.nst) (i := i) (F := LookRest x R ra t)
    hmo (Wn.keyP_of hh32 (Nat.zero_le _) hmo.pos hmo.ok.num).1 hkey hi hcx (by rw [h14S]; exact hwS) (by rw [h14S]; exact hwN.2.2) hdf hst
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
  have hh : s'.regs.rdi.toBitVec.toNat < x.us.length := by have h := rd_live2 hwf har hv; simp only [Handle] at *; lia
  have hwB : RdOK s'.regs.r15.toBitVec (4 * x.us.length) := by rw [h15S']; exact hrB
  have hback : ∀ m : Mem 64, m ⊨ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 24) 24 ∗ (NumCells x.S c' ∗ LookRest x R ra t) → m ⊨ Mem0 x R ra t c' := by
    intro m hm
    rw [mem0_eq, askRest_look hlo24]
    xsep hm
  rw [hspS, h14S] at hm'
  unfold LookRest at hback hm'
  rw [← h15S', ← hspS'] at hback hm'
  refine runs_of_wpS_cont (s := s') (m := s'.dmem) (M := Satisfies _) hj hm' ?_
  rcases hcase with ⟨r, hr, hr0, hs⟩ | ⟨h0, i', hi', hcx'⟩
  ·
    have hans1 : ans x.h = some true := MOK.at_key hs hh32
    have hne : ¬ BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by rw [hr]; intro h; exact hr0 (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    xrun hk
    all_goals try (exact absurd ‹_› hne)
    xend
    exact un_ret0 (c := c') (b := true) (by show s'.regs.rsp.toBitVec + 8#64 = _; rw [hspS']) hfr.2.2.1 hfr.2.1 hfr.2.2.2.1 ⟨hmo2, hn'⟩ hans1 rfl (hback m (by xsep hm))
  ·
    have h14S' : s'.regs.r14.toBitVec = x.S := by rw [hsv'.2.2.2.2.1]; exact h14S
    xstep 2
    all_goals try (exfalso; have h : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by assumption
                   rw [h0] at h; exact absurd h (by decide))
    refine wpS_fullEnd (S := x.S) (c := c') h14S' hwS (by xent) (fun f => ?_) fun f => ?_
    · exact full_out (c := c') (fun _ h => Or.inl h) (by lia) hsa.2.1 hfr.2.1.1 hfr.2.1.2.2.2.2.1 hfr.2.1.2.2.2.2.2 hfr.2.2.1 hfr.2.2.2.1 fun m hm => hback m (by xsep hm)
    xrun hk
    xcut (.miss v c')
    · exact ⟨hfr, hent, hv, hcp, by show BitVec.setWidth 64 (x.us.getD s'.regs.rdi.toBitVec.toNat 0#32) = _; rw [hdiS'], ⟨i', hi', hcx'⟩, hmo2, hn'⟩
    · exact hback m (by xsep hm)

set_option maxHeartbeats 1000000 in
theorem r_over3 {k : Nat} (hk : XInfixAt code_go k) (look : Wn.Key.KLookRuns) (ans : Handle → Option Bool) (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (v : Node) :
    (cuts ans x R ra t).Region (Out ans x R ra t) (.over3 v) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hcp, hkey, i, hi, hcx⟩ := hpre
  obtain ⟨hargsT, haccT, hal16, hlim, hretT⟩ := id hent
  obtain ⟨h14, h15, hbp, h13, hdi, hmd, hwf, har, hve, hspec, hmo, hlo⟩ := id hargsT
  obtain ⟨hrB, hwS, hwN, hsa⟩ := id haccT
  have hdiS : s.regs.rdi.toBitVec.toNat = x.h := by rw [hdiT]; exact hdi
  have h14S : s.regs.r14.toBitVec = x.S := by rw [hsaved.2.2.2.2.1]; exact h14
  have h15S : s.regs.r15.toBitVec = x.B := by rw [hsaved.2.2.2.2.2]; exact h15
  have hspS : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hh32 := live_lt hwf har hv
  have hlo24 : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hst : StackAt 16 (s.regs.rsp.toBitVec - 8#64) := by
    rw [hspS]
    exact StackArea.guard (slack := 16) (hsa.below (n := 8) (by lia)) (by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := t.regs.rsp.toBitVec.isLt; lia)
  rw [mem0_eq, askRest_look hlo24]
  refine wpS_label ?_
  refine Wn.Key.wpS_lookK look (Q := Wn.Key.Says (2 ^ 32) 65535 x.nst.num (CrP ans)) (N := x.nst.num) (k := keyP x.h 0 x.nst.num) (c := x.nst) (i := i) (F := LookRest x R ra t)
    hmo (Wn.keyP_of hh32 (Nat.zero_le _) hmo.pos hmo.ok.num).1 hkey hi hcx (by rw [h14S]; exact hwS) (by rw [h14S]; exact hwN.2.2) hdf hst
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
  have hh : s'.regs.rdi.toBitVec.toNat < x.us.length := by have h := rd_live2 hwf har hv; simp only [Handle] at *; lia
  have hwB : RdOK s'.regs.r15.toBitVec (4 * x.us.length) := by rw [h15S']; exact hrB
  have hback : ∀ m : Mem 64, m ⊨ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 24) 24 ∗ (NumCells x.S c' ∗ LookRest x R ra t) → m ⊨ Mem0 x R ra t c' := by
    intro m hm
    rw [mem0_eq, askRest_look hlo24]
    xsep hm
  rw [hspS, h14S] at hm'
  unfold LookRest at hback hm'
  rw [← h15S', ← hspS'] at hback hm'
  refine runs_of_wpS_cont (s := s') (m := s'.dmem) (M := Satisfies _) hj hm' ?_
  rcases hcase with ⟨r, hr, hr0, hs⟩ | ⟨h0, i', hi', hcx'⟩
  ·
    have hans1 : ans x.h = some true := MOK.at_key hs hh32
    have hne : ¬ BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by rw [hr]; intro h; exact hr0 (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    xrun hk
    all_goals try (exact absurd ‹_› hne)
    xend
    exact un_ret0 (c := c') (b := true) (by show s'.regs.rsp.toBitVec + 8#64 = _; rw [hspS']) hfr.2.2.1 hfr.2.1 hfr.2.2.2.1 ⟨hmo2, hn'⟩ hans1 rfl (hback m (by xsep hm))
  ·
    have h14S' : s'.regs.r14.toBitVec = x.S := by rw [hsv'.2.2.2.2.1]; exact h14S
    xstep 2
    all_goals try (exfalso; have h : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by assumption
                   rw [h0] at h; exact absurd h (by decide))
    refine wpS_fullEnd (S := x.S) (c := c') h14S' hwS (by xent) (fun f => ?_) fun f => ?_
    · exact full_out (c := c') (fun _ h => Or.inl h) (by lia) hsa.2.1 hfr.2.1.1 hfr.2.1.2.2.2.2.1 hfr.2.1.2.2.2.2.2 hfr.2.2.1 hfr.2.2.2.1 fun m hm => hback m (by xsep hm)
    xrun hk
    xcut (.m3 v c')
    · exact ⟨hfr, hent, hv, hcp, ⟨i', hi', hcx'⟩, hmo2, hn'⟩
    · exact hback m (by xsep hm)

end ConLecheX86.F2.Prove.F9.Un
