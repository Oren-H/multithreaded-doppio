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

variable {V : Tables2} {Λ : LvSide} [XHost]

set_option maxHeartbeats 16000000 in
/-- **The memo asked in vain**: a node of height class below 15 goes over to `inst_lr_go_b` at its miss (`hb`); else **the stack guard, the registers pushed, an application's function.** -/
theorem r_miss {k : Nat} (hk : XInfixAt LrCode.code_inst_lr_go k) {dm dd : Nat} (ih : LrBelow V Λ dm dd) (x : LrArgs V Λ)
    (R : SepProp) (ra : Int64) (t : MachineData) (G : Given V Λ dm dd x t)
    (hb : ∀ s, (cuts V Λ dd x R ra t).pre .miss s → (cuts V Λ dd x R ra t).mem .miss s s.dmem → cls x.img.us t.regs.rdi.toBitVec.toNat < 15 →
      Runs (Kraken.Labels.label! "inst_lr_go_b__miss") s (PostL V Λ dm dd x R ra t)) :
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
    have := three_le_unitsM v; (try simp only [Handle] at hspan); omega
  have hw1 : s.regs.rdi.toBitVec.toNat < x.img.us.length := by omega
  simp only [lrCells, LSt.init, StoreCells2, HotCellsApp2, HotCells, GoN.WalkCellsM, GoN.WalkCells, GoN.StateCells]
  rw [← h14, ← h15, ← hsp]
  xrun hk
  ·
    refine exit_runs (fun m hm => Runs.mono (hb _ ⟨hsp, hsaved, hdf, hdi, hdx, hcx⟩ ?_ (cls_of_byte (by rw [← hdi]; assumption))) (fun _ h => Or.inl h))
    rw [hsp, h14, h15] at hm
    simp only [cuts, lrCells, LSt.init, StoreCells2, HotCellsApp2, HotCells, GoN.WalkCellsM, GoN.WalkCells, GoN.StateCells]
    xsep hm
  ·
    xend
    exact lr_exh ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf (any_absorb (any_absorb (any_frame hm)))
  have hg : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
    have hlt : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hlt; rw [← hsp]; exact hlt
  have hdd48 : 48 + dm ≤ dd := by have := hrsp.2; omega
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by omega
  xrun hk
  ·
    rename_i h5
    xcut .notapp
    · refine ⟨⟨by rw [hsp], by rw [hdi], by rw [hbp], h12, hr13, h14, h15, hdf, hg⟩, fun f a h => ?_⟩
      rw [show hOf t = s.regs.rdi.toBitVec.toNat by rw [hdi], hv] at h
      cases h
      exact absurd rfl (tag_of_ne htg (by first | exact h5 | exact byte64_ne h5))
    · rw [hdx, hcx, hbx, hsp, h14, h15] at hm
      rw [show dd - 8 - 8 - 8 = dd - 24 by omega] at hm
      simp only [frameL, ite_true, frame3, lrCells, LSt.init, StoreCells2, HotCellsApp2, HotCells, GoN.WalkCellsM, GoN.WalkCells, GoN.StateCells]
      first | exact hm | xsep hm
  ·
    rename_i h5
    obtain ⟨f, a, rfl⟩ := view_tag5 (tag_of_eq (by omega) htg (by first | exact h5 | exact byte64_eq h5))
    obtain ⟨-, -, ⟨ea, hea⟩, -⟩ := ConLecheX86.F2.Prove.Walk.GoM.kids_app hdecT hv
    have hvT : x.st.viewE? (hOf t) = some (.app f a) := by show x.st.viewE? t.regs.rdi.toBitVec.toNat = _; rw [← hdi]; exact hv
    have ha32 : f < 2 ^ 32 := handle_lt32 hP.ok.wf hea
    have hU : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32 = BitVec.ofNat 32 f := hfl.1
    have hbpA : s.regs.rbp.toBitVec.toNat = dOf t := by rw [hbp]
    have hbpl : s.regs.rbp.toBitVec.toNat < satLbr := by rw [hbp]; exact hdl
    have hA' : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat = f := GoP.kid_val hU ha32
    generalize BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32) = A at hA' ⊢
    have hAl : A.toNat < x.img.us.length := by
      have := (MkApp.kid_facts2 hP.ok (by rw [hea]; rfl)).2.1; omega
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
        rw [show dd - 8 - 8 - 8 = dd - 24 by omega] at hm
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
        rw [show dd - 8 - 8 - 8 = dd - 24 by omega] at hm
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
        rw [show dd - 8 - 8 - 8 = dd - 24 by omega]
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
