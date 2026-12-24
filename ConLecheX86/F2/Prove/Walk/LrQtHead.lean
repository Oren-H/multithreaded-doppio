import ConLecheX86.F2.Prove.Walk.LrMiss
import ConLecheX86.F2.Prove.Walk.LrBC
import ConLecheX86.F2.Prove.Walk.LrQtKid

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.Walk.GoM (node_at cut_of_jbe nocut_of_jbe three_le_unitsM binNode tag_of_eq tag_of_ne view_tag5 byte64_eq byte64_ne)
open ConLecheX86.F2.Prove.Walk.Wn (keyN)

open ConLecheX86.F2.Prove.Walk.Whole (MeetsW)

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

variable {V : Tables2} {Λ : LvSide} [XHost]

theorem lrGo_args_regs {dm dd : Nat} {x : LrArgs V Λ} {t s : MachineData} (h : (lrGoC V Λ dm dd).args x t) (e : s.regs = t.regs) : (lrGoC V Λ dm dd).args x s := by
  refine ⟨h.1.of_regs e, ?_⟩
  have h2 := h.2
  rw [← e] at h2
  exact h2

theorem lAcc_regs {x : LrArgs V Λ} {t s : MachineData} (h : LAcc x t) (e : s.regs = t.regs) : LAcc x s := by
  unfold LAcc at h ⊢
  rw [e]; exact h

theorem jump_go {dm dd : Nat} (hgo : MeetsW (lrGoC V Λ dm dd) (lrX dd) dd (Kraken.Labels.label! "inst_lr_go")) {x : LrArgs V Λ} {R : SepProp} {ra : Int64} {t s : MachineData}
    (G : Given V Λ dm dd x t) (hregs : s.regs = t.regs) (hdf : s.df = false)
    (hm : s.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec (LSt.init x) ∗ R)) :
    Runs (Kraken.Labels.label! "inst_lr_go") s (PostL V Λ dm dd x R ra t) :=
  tail_jump hgo hregs hdf G.al G.dd64 G.stk (lrGo_args_regs (t := t.noMem) (s := s.noMem) G.args hregs) (lAcc_regs (t := t.noMem) (s := s.noMem) G.acc hregs) (fun _ => rfl)
    (fun u => by simp only [lrGoC, LPost, MachineData.noMem, hregs])
    (fun a u h => ⟨h.1, h.2.1.trans (congrArg _ hregs), h.2.2.1.trans (congrArg _ hregs), h.2.2.2.1, Kept.intro⟩) hm

theorem jump_low {dm dd : Nat} (hlow : MeetsW (B.lrGoBC V Λ dm dd) (lrX dd) dd (Kraken.Labels.label! "inst_lr_go_s")) {x : LrArgs V Λ} {R : SepProp} {ra : Int64} {t s : MachineData}
    (G : Given V Λ dm dd x t) (hc : cls x.img.us t.regs.rdi.toBitVec.toNat < 15) (hregs : s.regs = t.regs) (hdf : s.df = false)
    (hm : s.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec (LSt.init x) ∗ R)) :
    Runs (Kraken.Labels.label! "inst_lr_go_s") s (PostL V Λ dm dd x R ra t) := by
  refine tail_jump hlow hregs hdf G.al G.dd64 G.stk ?_ (lAcc_regs (t := t.noMem) (s := s.noMem) G.acc hregs) (fun _ => rfl)
    (fun u => by simp only [B.lrGoBC, lrGoC, LPost, MachineData.noMem, hregs])
    (fun a u h => ⟨h.1, h.2.1.trans (congrArg _ hregs), h.2.2.1.trans (congrArg _ hregs), h.2.2.2.1, Kept.intro⟩) hm
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hl, hr⟩ := lrGo_args_regs (t := t.noMem) (s := s.noMem) G.args hregs
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  have hc' : cls x.img.us s.noMem.regs.rdi.toBitVec.toNat < 15 := by rw [show s.noMem.regs = t.regs from hregs]; exact hc
  exact ⟨hc', by lia, hr⟩

namespace T

set_option maxHeartbeats 16000000 in
theorem r_entry {k : Nat} (hk : XInfixAt SpineCode.code_inst_lr_go_t k) {dm dd : Nat} (hgo : MeetsW (lrGoC V Λ dm dd) (lrX dd) dd (Kraken.Labels.label! "inst_lr_go"))
    (hlow : MeetsW (B.lrGoBC V Λ dm dd) (lrX dd) dd (Kraken.Labels.label! "inst_lr_go_s")) (ih : LrBelow V Λ dm dd) (x : LrArgs V Λ)
    (R : SepProp) (ra : Int64) (t : MachineData) (G : Given V Λ dm dd x t) :
    (cuts V Λ dd x R ra t).Region (PostL V Λ dm dd x R ra t) .entry := by
  xenter hk
  obtain ⟨hregs, hdf⟩ := hpre
  have hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hregs]
  have hbx : s.regs.rbx = t.regs.rbx := by rw [hregs]
  have hbp : s.regs.rbp = t.regs.rbp := by rw [hregs]
  have h12 : s.regs.r12 = t.regs.r12 := by rw [hregs]
  have h13 : s.regs.r13 = t.regs.r13 := by rw [hregs]
  have h14 : s.regs.r14 = t.regs.r14 := by rw [hregs]
  have h15 : s.regs.r15 = t.regs.r15 := by rw [hregs]
  have hdi : s.regs.rdi = t.regs.rdi := by rw [hregs]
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
    refine exit_runs (fun m hm => Runs.mono (jump_go hgo G hregs hdf ?_) (fun _ h => Or.inl h))
    rw [← oldPart_mark, hsp, h14, h15] at hm
    simp only [lrCells, LSt.init, StoreCells2, HotCellsApp2, HotCells, GoN.WalkCellsM, GoN.WalkCells, GoN.StateCells]
    xsep hm
  ·
    refine exit_runs (fun m hm => Runs.mono (jump_low hlow G (cls_of_byte (by rw [← hdi]; assumption)) hregs hdf ?_) (fun _ h => Or.inl h))
    rw [← oldPart_mark, hsp, h14, h15] at hm
    simp only [lrCells, LSt.init, StoreCells2, HotCellsApp2, HotCells, GoN.WalkCellsM, GoN.WalkCells, GoN.StateCells]
    xsep hm
  ·
    refine exit_runs (fun m hm => Runs.mono (jump_go hgo G hregs hdf ?_) (fun _ h => Or.inl h))
    rw [← oldPart_mark, hsp, h14, h15] at hm
    simp only [lrCells, LSt.init, StoreCells2, HotCellsApp2, HotCells, GoN.WalkCellsM, GoN.WalkCells, GoN.StateCells]
    xsep hm
  have h5 : (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = 5#8 := by assumption
  have hg : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
    have hlt : s.regs.rsp.toBitVec.ult x.ws.nst.wk.mark = false := by assumption
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hlt
    rw [show x.ws.nst.wk.mark = x.mark from hlaw.1] at hlt
    rw [← hsp]; exact Nat.le_trans hlaw.2 hlt
  rw [← oldPart_mark]
  have hdd48 : 48 + dm ≤ dd := by have := hrsp.2; lia
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨f, a, rfl⟩ := view_tag5 (tag_of_eq (by lia) htg (by first | exact h5 | exact byte64_eq h5))
  obtain ⟨-, -, ⟨ea, hea⟩, -⟩ := ConLecheX86.F2.Prove.Walk.GoM.kids_app hdecT hv
  have hvT : x.st.viewE? (hOf t) = some (.app f a) := by show x.st.viewE? t.regs.rdi.toBitVec.toNat = _; rw [← hdi]; exact hv
  have ha32 : f < 2 ^ 32 := handle_lt32 hP.ok.wf hea
  have hU : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32 = BitVec.ofNat 32 f := hfl.1
  have hbpA : s.regs.rbp.toBitVec.toNat = dOf t := by rw [hbp]
  have hbpl : s.regs.rbp.toBitVec.toNat < satLbr := by rw [hbp]; exact hdl
  xstep 3
  have hA' : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat = f := GoP.kid_val hU ha32
  generalize BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32) = A at hA' ⊢
  have hAl : A.toNat < x.img.us.length := by
    have := (MkApp.kid_facts2 hP.ok (by rw [hea]; rfl)).2.1; lia
  obtain ⟨va, hva1, -⟩ := node_at hP.ok hea
  have hnA : x.st.node? A.toNat = some (.e va) := by rw [hA']; exact node?_of_viewE hva1
  have heaA : x.st.decodeE A.toNat = some ea := by rw [hA']; exact hea
  have hD : Done x t x.st ⟨f, dOf t, ea, t.regs.rdi.toBitVec, 0, 0⟩ .f := ⟨a, hvT, rfl, rfl, rfl⟩
  have hin : ∀ s' : MachineData, s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 → s'.regs.rbx = s.regs.rdi → s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 →
      s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → InL x t s' 8 t.regs.rdi.toBitVec (dOf t) :=
    fun s' e1 e2 e3 e4 e5 e6 e7 e8 => ⟨by rw [e1, hsp], by rw [e2, hdi], by rw [e3]; exact hbpA, e4.trans h12, by rw [e5]; exact hr13, e6.trans h14, e7.trans h15, e8, hg⟩
  xrun hk
  ·
    rename_i hbit
    have hlp := (ConLecheX86.F2.Prove.F9.Lp.rd_lp2 hP.ok.arena hnA).mp hbit
    rw [hA'] at hlp
    xcut (.kn .f ⟨f, dOf t, ea, t.regs.rdi.toBitVec, 0, 0⟩ (LSt.init x))
    · exact ⟨hin _ rfl rfl rfl rfl rfl rfl rfl hdf, hA', hD, hc0, hea, hlp⟩
    · rw [hbx, hsp, h14, h15] at hm
      simp only [frameQ, lrCells, LSt.init, StoreCells2, HotCellsApp2, HotCells, GoN.WalkCellsM, GoN.WalkCells, GoN.StateCells]
      first | exact hm | xsep hm
  ·
    rename_i hbit hlt
    have hlp := lp_set hP.ok hnA hbit
    have hcut := cut_of_jbe hP.ok heaA hbpl rfl hlt
    rw [hA'] at hlp hcut
    rw [hbpA] at hcut
    xcut (.kl .f ⟨f, dOf t, ea, t.regs.rdi.toBitVec, 0, 0⟩ (LSt.init x))
    · exact ⟨hin _ rfl rfl rfl rfl rfl rfl rfl hdf, hA', hD, hc0, hea, hlp, hcut⟩
    · rw [hbx, hsp, h14, h15] at hm
      simp only [frameQ, lrCells, LSt.init, StoreCells2, HotCellsApp2, HotCells, GoN.WalkCellsM, GoN.WalkCells, GoN.StateCells]
      first | exact hm | xsep hm
  ·
    rename_i hbit hlt
    have hlp := lp_set hP.ok hnA hbit
    have hnc := nocut_of_jbe hP.ok heaA hbpl rfl hlt
    rw [hA'] at hlp hnc
    rw [hbpA] at hnc
    refine go_at (R := R) (ra := ra) ih G .f (κ := ⟨f, dOf t, ea, t.regs.rdi.toBitVec, 0, 0⟩) (c := LSt.init x) (by xtgt) (hin _ rfl rfl rfl rfl rfl rfl rfl hdf) hA' hc0 hea hlp hnc hD
      (by show dOf t < _; exact hdl) ?_ ?_ ?_
    · rw [hbx, hsp, h14, h15]
      simp only [frameQ, lrCells, LSt.init, StoreCells2, HotCellsApp2, HotCells, GoN.WalkCellsM, GoN.WalkCells, GoN.StateCells]
      first | exact entails_refl _ | xent
    · intro st h
      exact Runs.done (Or.inl h)
    · intro s' c' hin' hB
      xrun hk
      xcut (.kw .f ⟨f, dOf t, ea, t.regs.rdi.toBitVec, 0, 0⟩ x.st c' s'.regs.rax.toBitVec.toNat)
      · exact ⟨hin', rfl, hD, hB⟩
      · exact hm

end T

end ConLecheX86.F2.Prove.Walk.Lr
