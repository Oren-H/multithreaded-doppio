import ConLecheX86.F2.Prove.F9.UnTopC
import ConLecheX86.F2.Prove.F9.UnCall
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.F2.Prove.Walk.WkZero
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.F2.Prove.F9.Uc.CrForm
open ConLecheX86.F2.Prove.F9.UwCode
open ConLecheX86.F2.Prove.F9.Cr (MOK SameNum)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc)

namespace ConLecheX86.F2.Prove.F9.Un.Top
open ConLecheX86.F2.Prove.F9.Uc (ucExit)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW)
open ConLecheX86.F2.Prove.F9.Uc.Top (restE sorryHOf ucExit_notStr)
open ConLecheX86.Prove.F9.Uc (ucAns ucAns_spec hasStrLitH_eq mentionsSorryH_eq ClassAt)

variable [XHost]

def yOf (x : GArgs) (md : Nat) (c : NumSt) : NArgs := ⟨x.S, x.B, x.st, x.img.us, md, c, x.lo, x.lim, x.h⟩

omit [XHost] in
theorem go_split (x : GArgs) (ra : Int64) (t : MachineData) (f md : Nat) (c0 : NumSt) :
    ∃ G : SepProp, ∀ (c : NumSt) (R : SepProp), NumCells x.S c ∗ Rest x R ra t f = UnCells (yOf x md c0) c (t.regs.rsp.toBitVec - 40#64) ∗ (G ∗ R) := by
  refine ⟨((x.S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((x.S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((x.S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 x.S x.img.tapp ∗ HotCellsLam2 x.S x.img.tlam ∗ HotCellsPi2 x.S x.img.tpi ∗ EnvCells x.S x.e ∗ FuelCell x.S f ∗ LitCell x.S x.lr ∗
    (ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) x.hs) ∗ ((x.S + 532#64) ↦₃₂ x.gen) ∗ ((x.S + 928#64) ↦₆₄ x.A) ∗ (x.A ↦₆₄* x.aws) ∗
    (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗
    memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗ ((t.regs.rsp.toBitVec - 40#64) ↦₃₂ BitVec.ofNat 32 x.h) ∗ memRegion (t.regs.rsp.toBitVec - 40#64 + BitVec.ofNat 64 4) 4, fun c R => ?_⟩
  simp only [Rest, UMem, UFrame, Uc.CrForm.TopCells, Cr.TopCells, UnCells, yOf, StoreCells2]
  generalize NumCells x.S c = N
  ac_rfl

omit [XHost] in
theorem cells_whole (y : NArgs) {r : BitVec 64} (h : 8 ≤ r.toNat) : WholeCells y (r - 8#64) = ∃∗ c, UnCells y c r := by
  have h32 := r.isLt
  have e : (r - 8#64).toNat + 8 - y.lo.toNat = r.toNat - y.lo.toNat := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  unfold WholeCells UnCells
  rw [e, sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right]

omit [XHost] in
theorem sat_exists_left {P : NumSt → SepProp} {F : SepProp} {m : Mem 64} (h : m ⊨ (∃∗ c, P c) ∗ F) : ∃ c, m ⊨ P c ∗ F := by
  rw [sepExists_sepConj] at h
  obtain ⟨hh, ⟨c, h1⟩, h2⟩ := h
  exact ⟨c, hh, h1, h2⟩

omit [XHost] in
theorem drop_mid {P G R : SepProp} : P ∗ (G ∗ R) ⊢ anyHeap ∗ R := by
  rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)

theorem r_go1 {k : Nat} (hk : XInfixAt code_top k) (hG : ∀ ans, MeetsW (unGoC ans) Full 0 (Kraken.Labels.label! "uw_go")) (x : GArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) (f : Nat) :
    (cuts x R ra t).Region (ucTopN.Outcome 0 x R ra t) (.go1 c f) := by
  xenter hk
  obtain ⟨⟨hbx, hsp, hbp, h14, h15, hdf, hkept⟩, hent, hcls, hmo, hfl⟩ := hpre
  obtain ⟨⟨htop, -, h112⟩, ⟨hacc, hN⟩, hal16, -⟩ := id hent
  obtain ⟨hS, hB, hdiT, hok, henv, hnode, hHN, hHW, hHS, hSL, -, -, hlolim, -, -, -⟩ := htop
  obtain ⟨hsa, hea, hrH, hrL, -, -, -, harea⟩ := hacc
  have hrt := t.regs.rsp.toBitVec.isLt
  have e40 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hv : ∃ e, x.st.viewE? x.h = some e := by
    obtain ⟨v, hv⟩ := hnode; exact ⟨v, ConLecheX86.Prove.F9.Lp.viewE_of_node hv⟩
  have hh32 : @LT.lt Nat _ x.h (2 ^ 32) := by obtain ⟨v, hv⟩ := hnode; exact (ConLecheX86.Prove.Store.handle_bounds hok.wf hv).2
  have hlink := hasStrLitH_eq hok.wf hv
  have hex := ucExit_notStr hcls
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have hc : MeetsW (unGoBelow (ucAns x.st (0)) (x.h + 1)) Full 0 (Kraken.Labels.label! "uw_go") :=
    fun y R' ra' t' hcall hargs hacc hstk => hG _ y R' ra' t' hcall hargs.1 hacc hstk
  generalize hM0 : NumCells x.S c ∗ Rest x R ra t f = M0
  xrun hk
  rw [← hM0]
  obtain ⟨G, hGo⟩ := go_split x ra t f (0) c
  rw [hGo, ← hsp]
  refine wpS_callUn (y := yOf x (0) c) (c := c) (F := G ∗ R) (by xtgt) hc (entails_refl _) h14s (by show s.regs.r15.toBitVec = x.B; rw [h15]; exact hB)
    (by show s.regs.rbp.toBitVec.toNat < 2 ^ 32; rw [hbp]; exact hh32) rfl hbp (by show (0 : Nat) < 2 ^ 32; decide) hok.wf2 hok.arena hnode (ucAns_spec hok.wf) hmo
    (by show x.lo.toNat + 32 ≤ x.lim.toNat; lia) (Nat.lt_succ_self _) hsa.2.1 hsa.state hN (by show x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat; lia) ?_
    (by show s.regs.rsp.toBitVec.toNat % 16 = 0; lia) hdf ?_ ?_ ?_
  · have := harea.below (n := 48) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  · intro s2 b c' hb hrax hm' hs'
    show wpS _ _ _ _ (Satisfies (UnCells (yOf x (0) c) c' s.regs.rsp.toBitVec ∗ (G ∗ R)))
    rw [show s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 from hsp, ← hGo]
    generalize hMm : NumCells x.S c' ∗ Rest x R ra t f = Mm
    have hdrop : ∀ {m : Mem 64}, m ⊨ Mm → m ⊨ anyHeap ∗ R := fun h => by rw [← hMm, hGo] at h; exact Satisfies.mono drop_mid h
    cases b
    ·
      have hr0 : s2.regs.rax.toBitVec = 0#64 := hrax
      have hans : ucAns x.st (0) x.h = some false := hb
      xrun hk
      all_goals try (exfalso
                     have h : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
                     rw [hr0] at h; exact absurd h (by decide))
      xend
      refine top_end ⟨GiveUp.decline, h14, h15, rfl, hkept⟩ (Or.inr ⟨.decline, ?_, rfl⟩) (hdrop hm)
      rw [hex, hlink, hans]; rfl
    ·
      have hr1 : s2.regs.rax.toBitVec = 1#64 := hrax
      have hans : ucAns x.st (0) x.h = some true := hb
      xrun hk
      all_goals try (exfalso
                     have h : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
                     rw [hr1] at h; exact absurd h (by decide))
      xcut (.men c' f)
      · refine ⟨⟨hbx, hsp, hbp, h14, h15, rfl, hkept⟩, hent, ?_, hm'.ok, hfl⟩
        rw [hex, hlink, hans]; rfl
      · rw [hMm]; exact hm
  · intro ra' a' s' hg hm
    refine Runs.done (Or.inl (top_end (GiveUpAt.trans hg.1 h14 h15 ⟨hkept.1, hkept.2.1, hkept.2.2.1, hkept.2.2.2⟩) (Or.inl hg.2) (Satisfies.mono ?_ hm)))
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)
  ·
    intro st h
    have hm := h.2.2.2.2.2
    rw [cells_whole _ (r := s.regs.rsp.toBitVec) (by lia)] at hm
    obtain ⟨c', hm⟩ := sat_exists_left hm
    rw [hsp, ← hGo] at hm
    exact Runs.done (Or.inr ⟨.full c' f, h.1, ⟨⟨⟨(congrArg UInt64.toBitVec h.2.1).trans hbx, h.2.2.1.trans h14, h.2.2.2.1.trans h15, h.2.2.2.2.1, Kept.intro⟩, hent, hfl⟩, hm⟩, by first | decide | exact Nat.succ_pos _⟩)

theorem r_go2 {k : Nat} (hk : XInfixAt code_top k) (hG : ∀ ans, MeetsW (unGoC ans) Full 0 (Kraken.Labels.label! "uw_go")) (x : GArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) (f : Nat) :
    (cuts x R ra t).Region (ucTopN.Outcome 0 x R ra t) (.go2 c f) := by
  xenter hk
  obtain ⟨⟨hbx, hsp, hbp, h14, h15, hdf, hkept⟩, hent, hcls, hmo, hfl⟩ := hpre
  obtain ⟨⟨htop, -, h112⟩, ⟨hacc, hN⟩, hal16, -⟩ := id hent
  obtain ⟨hS, hB, hdiT, hok, henv, hnode, hHN, hHW, hHS, hSL, -, -, hlolim, -, -, -⟩ := htop
  obtain ⟨hsa, hea, hrH, hrL, -, -, -, harea⟩ := hacc
  have hrt := t.regs.rsp.toBitVec.isLt
  have e40 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hv : ∃ e, x.st.viewE? x.h = some e := by
    obtain ⟨v, hv⟩ := hnode; exact ⟨v, ConLecheX86.Prove.F9.Lp.viewE_of_node hv⟩
  have hh32 : @LT.lt Nat _ x.h (2 ^ 32) := by obtain ⟨v, hv⟩ := hnode; exact (ConLecheX86.Prove.Store.handle_bounds hok.wf hv).2
  have hlink := mentionsSorryH_eq (md := sorryHOf x.toCArgs) hok.wf hSL.1 hv
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have hc : MeetsW (unGoBelow (ucAns x.st (sorryHOf x.toCArgs)) (x.h + 1)) Full 0 (Kraken.Labels.label! "uw_go") :=
    fun y R' ra' t' hcall hargs hacc hstk => hG _ y R' ra' t' hcall hargs.1 hacc hstk
  have hhs : 24 < x.hs.length := by have := hHS.1; lia
  have hrd24 : RdOK (s.regs.r14.toBitVec + 8288#64) 4 := by
    have := hrH.sub 96 4 (by lia)
    rw [h14s]; rwa [show x.S + 8192#64 + BitVec.ofNat 64 96 = x.S + 8288#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  refine wpS_label ?_
  refine ConLecheX86.F2.Prove.Walk.Wn.wpS_entsZero (S := x.S) (c := c) (F := Rest x R ra t f) h14s hsa.state (entails_refl _) ?_
  have hmo : MOK (ucAns x.st (sorryHOf x.toCArgs)) (ConLecheX86.F2.Prove.Walk.Wn.setEnts c 0#32) := ⟨ConLecheX86.F2.Prove.Walk.Wn.setEnts_ok hmo.ok _, hmo.num, hmo.pos, hmo.first, hmo.second⟩
  generalize ConLecheX86.F2.Prove.Walk.Wn.setEnts c 0#32 = c at hmo ⊢
  generalize hM0 : NumCells x.S c ∗ Rest x R ra t f = M0
  have hrd : MemRd (Satisfies M0) (s.regs.r14.toBitVec + 8288#64) .W32 (x.hs.getD 24 0#32) := by
    obtain ⟨Z, hZ⟩ := rest_h24 x R ra t f hhs
    exact MemRd.of_pts32 (F := NumCells x.S c ∗ Z) (Entails.of_eq (by rw [← hM0, hZ, h14s]; exact sepConj_left_comm _ _ _))
  generalize hmd : x.hs.getD 24 0#32 = w at hrd
  have hw : (BitVec.setWidth 64 w).toNat = x.V.wk.get .sorryAxName := by
    have hlt := w.isLt
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by lia), ← hmd]; exact hHS.2
  xrun hk
  rw [← hM0]
  obtain ⟨G, hGo⟩ := go_split x ra t f (sorryHOf x.toCArgs) c
  rw [hGo, ← hsp]
  refine wpS_callUn (y := yOf x (sorryHOf x.toCArgs) c) (c := c) (F := G ∗ R) (by xtgt) hc (entails_refl _) h14s (by show s.regs.r15.toBitVec = x.B; rw [h15]; exact hB)
    (by show s.regs.rbp.toBitVec.toNat < 2 ^ 32; rw [hbp]; exact hh32) hw hbp (by show x.V.wk.get .sorryAxName < 2 ^ 32; rw [← hHS.2]; exact (x.hs.getD 24 0#32).isLt) hok.wf2 hok.arena hnode (ucAns_spec hok.wf) hmo
    (by show x.lo.toNat + 32 ≤ x.lim.toNat; lia) (Nat.lt_succ_self _) hsa.2.1 hsa.state hN (by show x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat; lia) ?_
    (by show s.regs.rsp.toBitVec.toNat % 16 = 0; lia) hdf ?_ ?_ ?_
  · have := harea.below (n := 48) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  · intro s2 b c' hb hrax hm' hs'
    show wpS _ _ _ _ (Satisfies (UnCells (yOf x (sorryHOf x.toCArgs) c) c' s.regs.rsp.toBitVec ∗ (G ∗ R)))
    rw [show s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 from hsp, ← hGo]
    generalize hMm : NumCells x.S c' ∗ Rest x R ra t f = Mm
    have hdrop : ∀ {m : Mem 64}, m ⊨ Mm → m ⊨ anyHeap ∗ R := fun h => by rw [← hMm, hGo] at h; exact Satisfies.mono drop_mid h
    cases b
    ·
      have hr0 : s2.regs.rax.toBitVec = 0#64 := hrax
      have hans : ucAns x.st (sorryHOf x.toCArgs) x.h = some false := hb
      xrun hk
      all_goals try (exfalso
                     have h : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
                     rw [hr0] at h; exact absurd h (by decide))
      xend
      refine top_end ⟨GiveUp.decline, h14, h15, rfl, hkept⟩ (Or.inr ⟨.decline, ?_, rfl⟩) (hdrop hm)
      rw [hcls]; unfold restE; rw [hlink, hans]; rfl
    ·
      have hr1 : s2.regs.rax.toBitVec = 1#64 := hrax
      have hans : ucAns x.st (sorryHOf x.toCArgs) x.h = some true := hb
      xrun hk
      all_goals try (exfalso
                     have h : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
                     rw [hr1] at h; exact absurd h (by decide))
      xend
      refine top_end ⟨GiveUp.reject, h14, h15, rfl, hkept⟩ (Or.inr ⟨.reject, ?_, rfl⟩) (hdrop hm)
      rw [hcls]; unfold restE; rw [hlink, hans]; rfl
  · intro ra' a' s' hg hm
    refine Runs.done (Or.inl (top_end (GiveUpAt.trans hg.1 h14 h15 ⟨hkept.1, hkept.2.1, hkept.2.2.1, hkept.2.2.2⟩) (Or.inl hg.2) (Satisfies.mono ?_ hm)))
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)
  ·
    intro st h
    have hm := h.2.2.2.2.2
    rw [cells_whole _ (r := s.regs.rsp.toBitVec) (by lia)] at hm
    obtain ⟨c', hm⟩ := sat_exists_left hm
    rw [hsp, ← hGo] at hm
    exact Runs.done (Or.inr ⟨.full c' f, h.1, ⟨⟨⟨(congrArg UInt64.toBitVec h.2.1).trans hbx, h.2.2.1.trans h14, h.2.2.2.1.trans h15, h.2.2.2.2.1, Kept.intro⟩, hent, hfl⟩, hm⟩, by first | decide | exact Nat.succ_pos _⟩)

end ConLecheX86.F2.Prove.F9.Un.Top
