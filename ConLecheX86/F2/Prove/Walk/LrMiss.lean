import ConLecheX86.F2.Prove.Walk.LrEnds
import ConLecheX86.F2.Prove.Walk.GoMMiss
import ConLecheX86.F2.Prove.Walk.ClassRoom

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.Walk.GoM (node_at cut_of_jbe nocut_of_jbe three_le_unitsM frame3 frame5 binNode tag_of_eq tag_of_ne
  view_tag5 view_tag8 view_tag11 byte64_eq byte64_ne addr_sub top_addr any_frame any_absorb)

open ConLecheX86.F2.Prove.Walk.Wn (keyN slotN)

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

variable {V : Tables2} {Λ : LvSide}

def OldRest (s14 wbase : BitVec 64) (m : GoN.MemN) : SepProp :=
  (((s14 + 532#64) ↦₃₂ m.gen) ∗ ((s14 + 928#64) ↦₆₄ wbase) ∗ (wbase ↦₆₄* m.ws) ∗ ((s14 + 3840#64) ↦₆₄ m.c48)) ∗
    ((s14 + 3640#64) ↦₃₂ Wn.numW m.nst.num) ∗ ((s14 + 3644#64) ↦₃₂ Wn.numW m.nst.old) ∗ ((s14 + 3648#64) ↦₆₄ ConLecheX86.Hand.Kept.wnStep) ∗
    ((s14 + Wn.oWn) ↦₆₄* m.nst.wn) ∗ ((s14 + 3896#64) ↦₃₂ m.nst.wk.tree) ∗ ((s14 + 3900#64) ↦₃₂ m.nst.wk.turn) ∗ ((s14 + 3904#64) ↦₃₂ m.nst.wk.ser) ∗
    ((s14 + 3908#64) ↦₃₂ m.nst.wk.ents) ∗ ((s14 + 3936#64) ↦₆₄ m.nst.wk.acct) ∗ ((s14 + 3944#64) ↦₆₄ m.nst.wk.took) ∗ ((s14 + 3912#64) ↦₃₂ m.nst.wk.kept) ∗ ((s14 + ConLecheX86.Hand.Kept.WkTab.oNd) ↦₆₄* m.nst.wk.nodes) ∗
    ((s14 + ConLecheX86.Hand.Kept.WkTab.oWk1) ↦₆₄* m.nst.wk.tab.take (2 * ConLecheX86.Hand.Kept.WkTab.wkFront)) ∗
    ((s14 + ConLecheX86.Hand.Kept.WkTab.oWk) ↦₆₄* m.nst.wk.tab.drop (2 * ConLecheX86.Hand.Kept.WkTab.wkFront))

theorem oldPart_mark (s14 wbase : BitVec 64) (m : GoN.MemN) : GoN.OldPart s14 wbase m = ((s14 + 96#64) ↦₆₄ m.nst.wk.mark) ∗ OldRest s14 wbase m := by
  unfold GoN.OldPart OldRest Wn.NumCells ConLecheX86.Hand.Kept.WkTab.WkCells ConLecheX86.Hand.Kept.WkTab.wkHints
  ac_rfl

theorem law_of {x : LrArgs V Λ} {B S : BitVec 64} {c : LSt V Λ} {A D R : SepProp} {m : DataMem} (h : m ⊨ A ∗ D ∗ (lrCells x B S c ∗ R)) :
    c.ws.nst.wk.mark = x.mark ∧ x.lim.toNat ≤ x.mark.toNat := by
  rw [show lrCells x B S c = GoN.MarkLaw x.mark x.lim c.ws ∗ lrCellsW x B S c from lrCells_law x x.mark B S c,
    show A ∗ D ∗ ((GoN.MarkLaw x.mark x.lim c.ws ∗ lrCellsW x B S c) ∗ R) = GoN.MarkLaw x.mark x.lim c.ws ∗ (A ∗ D ∗ lrCellsW x B S c ∗ R) by ac_rfl] at h
  obtain ⟨g, hh, -⟩ := h
  rw [GoN.MarkLaw, pure_sepConj] at hh
  exact hh.1

variable [XHost]

theorem wpS_known {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp} {φ : Prop} (h : ∀ m : DataMem, (m ⊨ P) → φ)
    (h2 : φ → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := fun m hm => h2 (h m hm) m hm

set_option maxHeartbeats 16000000 in
theorem r_miss {k : Nat} (hk : XInfixAt LrCode.code_inst_lr_go k) {dm dd : Nat} (ih : LrTBelow V Λ dm dd) (x : LrArgs V Λ)
    (R : SepProp) (ra : Int64) (t : MachineData) (G : Given V Λ dm dd x t)
    (hb : ∀ s, (cuts V Λ dd x R ra t).pre .miss s → (cuts V Λ dd x R ra t).mem .miss s s.dmem → cls x.img.us t.regs.rdi.toBitVec.toNat < 15 →
      Runs (Kraken.Labels.label! "inst_lr_go_b__miss") s (PostL V Λ dm dd x R ra t))
    (hd : ∀ s, (cuts V Λ dd x R ra t).pre .miss s → (cuts V Λ dd x R ra t).mem .miss s s.dmem → Runs (Kraken.Labels.label! "inst_lr_go_d") s (PostL V Λ dm dd x R ra t)) :
    (cuts V Λ dd x R ra t).Region (PostL V Λ dm dd x R ra t) (.miss) := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hdi, hdx, hcx⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hP, hdi32, hdecT, hlpT, hdl, hcutT, hc48, hlim, hrsp⟩ := id G.args
  obtain ⟨hsa, hva, hwW, hrA, hwT, hla⟩ := id G.acc
  have hstk := G.stk
  have hdd := G.dd64
  simp only [MachineData.noMem] at hdi32 hdecT hlpT hdl hcutT hc48 hrsp hsa hva hla
  have hc0 : LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec (LSt.init x) := LOK.init hP hva hla
  have hsat : satLbr = 65535 := rfl
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.state
  have hwB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hsa.arena
  have hcap : x.img.us.length ≤ 2 ^ 32 := by rw [hP.ok.arena.len]; exact hP.ok.wf2.cap_le
  have hsw : WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd + 8) := by rw [hsp]; exact hstk.2
  have hsr : RdOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd + 8) := by rw [hsp]; exact hstk.1
  have hr13 : s.regs.r13.toBitVec = keyN 0 (dOf t) x.gen.toNat := by rw [h13]; exact hc48
  obtain ⟨v, hv, htg, hfl, hspan⟩ := node_at hP.ok hdecT
  rw [← hdi] at hdecT hv htg hfl hspan hdi32
  have hw3 : s.regs.rdi.toBitVec.toNat + 3 ≤ x.img.us.length := by
    have := three_le_unitsM v; (try simp only [Handle] at hspan); lia
  have hw1 : s.regs.rdi.toBitVec.toNat < x.img.us.length := by lia
  refine wpS_known (fun m hm => law_of hm) fun hlaw => ?_
  simp only [lrCells, LSt.init, StoreCells2, HotCellsApp2, HotCells, GoN.WalkCellsM, GoN.WalkCells, GoN.StateCells]
  rw [← h14, ← h15, ← hsp]
  rw [oldPart_mark]
  xrun hk
  ·
    refine exit_runs (fun m hm => Runs.mono (hb _ ⟨hsp, hsaved, hdf, hdi, hdx, hcx⟩ ?_ (cls_of_byte (by rw [← hdi]; assumption))) (fun _ h => Or.inl h))
    rw [← oldPart_mark, hsp, h14, h15] at hm
    simp only [cuts, lrCells, LSt.init, StoreCells2, HotCellsApp2, HotCells, GoN.WalkCellsM, GoN.WalkCells, GoN.StateCells]
    xsep hm
  ·
    refine exit_runs (fun m hm => Runs.mono (hd _ ⟨hsp, hsaved, hdf, hdi, hdx, hcx⟩ ?_) (fun _ h => Or.inl h))
    rw [← oldPart_mark, hsp, h14, h15] at hm
    simp only [cuts, lrCells, LSt.init, StoreCells2, HotCellsApp2, HotCells, GoN.WalkCellsM, GoN.WalkCells, GoN.StateCells]
    xsep hm
  have hg : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
    have hlt : s.regs.rsp.toBitVec.ult x.ws.nst.wk.mark = false := by assumption
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hlt
    rw [show x.ws.nst.wk.mark = x.mark from hlaw.1] at hlt
    rw [← hsp]; exact Nat.le_trans hlaw.2 hlt
  rw [← oldPart_mark]
  have hdd48 : 48 + dm ≤ dd := by have := hrsp.2; lia
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  xrun hk
  ·
    rename_i h5
    xcut .notapp
    · refine ⟨⟨by rw [hsp], by rw [hdi], by rw [hbp], h12, hr13, h14, h15, hdf, hg⟩, fun f a h => ?_⟩
      rw [show hOf t = s.regs.rdi.toBitVec.toNat by rw [hdi], hv] at h
      cases h
      exact absurd rfl (tag_of_ne htg (by first | exact h5 | exact byte64_ne h5))
    · rw [hdx, hcx, hbx, hsp, h14, h15] at hm
      rw [show dd - 8 - 8 - 8 = dd - 24 by lia] at hm
      simp only [frameL, ite_true, frame3, lrCells, LSt.init, StoreCells2, HotCellsApp2, HotCells, GoN.WalkCellsM, GoN.WalkCells, GoN.StateCells]
      first | exact hm | xsep hm
  ·
    rename_i h5
    obtain ⟨f, a, rfl⟩ := view_tag5 (tag_of_eq (by lia) htg (by first | exact h5 | exact byte64_eq h5))
    obtain ⟨-, -, ⟨ea, hea⟩, -⟩ := ConLecheX86.F2.Prove.Walk.GoM.kids_app hdecT hv
    have hvT : x.st.viewE? (hOf t) = some (.app f a) := by show x.st.viewE? t.regs.rdi.toBitVec.toNat = _; rw [← hdi]; exact hv
    have ha32 : f < 2 ^ 32 := handle_lt32 hP.ok.wf hea
    have hU : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32 = BitVec.ofNat 32 f := hfl.1
    have hbpA : s.regs.rbp.toBitVec.toNat = dOf t := by rw [hbp]
    have hbpl : s.regs.rbp.toBitVec.toNat < satLbr := by rw [hbp]; exact hdl
    have hA' : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat = f := GoP.kid_val hU ha32
    generalize BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32) = A at hA' ⊢
    have hAl : A.toNat < x.img.us.length := by
      have := (MkApp.kid_facts2 hP.ok (by rw [hea]; rfl)).2.1; lia
    obtain ⟨va, hva1, -⟩ := node_at hP.ok hea
    have hnA : x.st.node? A.toNat = some (.e va) := by rw [hA']; exact node?_of_viewE hva1
    have heaA : x.st.decodeE A.toNat = some ea := by rw [hA']; exact hea
    have hD : Done x t x.st ⟨f, dOf t, ea, t.regs.rdi.toBitVec, 0, 0⟩ .f := ⟨a, hvT, rfl, rfl, rfl⟩
    xrun hk
    ·
      rename_i hbit
      have hlp := (ConLecheX86.F2.Prove.F9.Lp.rd_lp2 hP.ok.arena hnA).mp hbit
      rw [hA'] at hlp
      xcut (.kn .f ⟨f, dOf t, ea, t.regs.rdi.toBitVec, 0, 0⟩ (LSt.init x))
      · exact ⟨⟨by rw [hsp]; rfl, by rw [hdi], hbpA, h12, hr13, h14, h15, hdf, hg⟩, hA', hD, hc0, hea, hlp⟩
      · rw [hdx, hcx, hbx, hsp, h14, h15] at hm
        rw [show dd - 8 - 8 - 8 = dd - 24 by lia] at hm
        simp only [frameL, Site.depth, ite_true, frame3, lrCells, LSt.init, StoreCells2, HotCellsApp2, HotCells, GoN.WalkCellsM, GoN.WalkCells, GoN.StateCells]
        first | exact hm | xsep hm
    ·
      rename_i hbit hlt
      have hlp := lp_set hP.ok hnA hbit
      have hcut := cut_of_jbe hP.ok heaA hbpl rfl hlt
      rw [hA'] at hlp hcut
      rw [hbpA] at hcut
      xcut (.kl .f ⟨f, dOf t, ea, t.regs.rdi.toBitVec, 0, 0⟩ (LSt.init x))
      · exact ⟨⟨by rw [hsp]; rfl, by rw [hdi], hbpA, h12, hr13, h14, h15, hdf, hg⟩, hA', hD, hc0, hea, hlp, hcut⟩
      · rw [hdx, hcx, hbx, hsp, h14, h15] at hm
        rw [show dd - 8 - 8 - 8 = dd - 24 by lia] at hm
        simp only [frameL, Site.depth, ite_true, frame3, lrCells, LSt.init, StoreCells2, HotCellsApp2, HotCells, GoN.WalkCellsM, GoN.WalkCells, GoN.StateCells]
        first | exact hm | xsep hm
    ·
      rename_i hbit hlt
      have hlp := lp_set hP.ok hnA hbit
      have hnc := nocut_of_jbe hP.ok heaA hbpl rfl hlt
      rw [hA'] at hlp hnc
      rw [hbpA] at hnc
      refine go_at (R := R) (ra := ra) ih G .f (κ := ⟨f, dOf t, ea, t.regs.rdi.toBitVec, 0, 0⟩) (c := LSt.init x) (by xtgt) ⟨by rw [hsp]; rfl, by rw [hdi], hbpA, h12, hr13, h14, h15, hdf, hg⟩ hA' hc0 hea hlp hnc hD (by show dOf t < _; exact hdl) ?_ ?_ ?_
      · rw [hdx, hcx, hbx, hsp, h14, h15]
        rw [show dd - 8 - 8 - 8 = dd - 24 by lia]
        simp only [frameL, Site.depth, ite_true, frame3, lrCells, LSt.init, StoreCells2, HotCellsApp2, HotCells, GoN.WalkCellsM, GoN.WalkCells, GoN.StateCells]
        first | exact entails_refl _ | xent
      · intro st h
        exact Runs.done (Or.inl h)
      · intro s' c' hin' hB
        xrun hk
        xcut (.kw .f ⟨f, dOf t, ea, t.regs.rdi.toBitVec, 0, 0⟩ x.st c' s'.regs.rax.toBitVec.toNat)
        · exact ⟨hin', rfl, hD, hB⟩
        · exact hm

end ConLecheX86.F2.Prove.Walk.Lr
