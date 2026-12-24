import ConLecheX86.F2.Prove.Walk.LrDCuts
import ConLecheX86.F2.Prove.Walk.LrKnBase
import ConLecheX86.F2.Prove.Walk.LrOver
import ConLecheX86.F2.Prove.Walk.WkPoint

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Hand.Kept.WkTab (WkSt WkOK)
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.Walk.GoM (frame3 fold3 any_absorb any_frame)
open ConLecheX86.F2.Prove.Walk.Wn (keyN slotN nPut nRes wnWords oWn)

namespace ConLecheX86.F2.Prove.Walk.Lr.D
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.Wn (IsPlace WkInv NumCells)
open ConLecheX86.F2.Prove.Walk.Wn.Look (LookRunsAt door_runs_at)

variable {V : Tables2} {Λ : LvSide} [XHost]

set_option maxHeartbeats 4000000 in
theorem ask_d {dm dd : Nat} (ask : LookRunsAt "wk_ask") {ko : Nat} (hko : XInfixAt WkDeepCode.l1 ko) {x : LrArgs V Λ} {R : SepProp} {ra : Int64}
    {t : MachineData} (G : Given V Λ dm dd x t) (h24 : 24 ≤ dd) (hg : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat)
    (hmiss : ∀ (w : WkSt) (i : Wn.Place), Given V Λ dm dd (x.far w i) t → ∀ s', (cuts V Λ dd (x.far w i) R ra t).pre .miss s' →
      (cuts V Λ dd (x.far w i) R ra t).mem .miss s' s'.dmem → Runs (Kraken.Labels.label! "inst_lr_go_d__visit") s' (PostL V Λ dm dd (x.far w i) R ra t)) :
    ∀ s, (Lr.cuts V Λ dd x R ra t).pre .miss s → (Lr.cuts V Λ dd x R ra t).mem .miss s s.dmem → Runs (Kraken.Labels.label! "inst_lr_go_d__ask") s (PostL V Λ dm dd x R ra t) := by
  intro s hpre hm
  obtain ⟨hsp, hsaved, hdf, hdi, hdx, hcx⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hP, hdi32, hdecT, hlpT, hdl, hcutT, -⟩ := id G.args
  obtain ⟨hsa, hva, hwW, hrA, ⟨hwT, hwK⟩, hla⟩ := id G.acc
  have hstk := G.stk
  have hdd := G.dd64
  simp only [MachineData.noMem] at hdi32 hdecT hlpT hdl hcutT hsa hva hwT hwK hla
  have hc0 : LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec (LSt.init x) := LOK.init hP hva hla
  obtain ⟨hno, hnum, hg1, hni, hold, hwi⟩ := id hP.memo
  have hrs : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  refine door_runs_at (x := ⟨lrRest Λ.ks Λ.us x.args x.vs.length, x.args, x.vs.length, x.q, x.st, t.regs.rdi.toBitVec.toNat, t.regs.rbp.toBitVec.toNat, x.ws.nst⟩)
    (F := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 24) ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗ GoN.StateCells t.regs.r14.toBitVec x.lim x.top x.k ∗
        (((t.regs.r14.toBitVec + 532#64) ↦₃₂ x.ws.gen) ∗ ((t.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* x.ws.ws) ∗ ((t.regs.r14.toBitVec + 3840#64) ↦₆₄ x.ws.c48)) ∗
        ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs ∗ GoN.MarkLaw x.mark x.lim x.ws ∗ Λ.cells t.regs.r15.toBitVec t.regs.r14.toBitVec x.li) ∗ R)
    hko ask ⟨hno, by rw [hnum]; exact hg1, by rw [hnum]; exact hwi, hdi32, hdl, by show s.regs.rdx.toBitVec = _; rw [hdx, hnum]⟩
    ⟨by show WrOK s.regs.r14.toBitVec 4096; rw [h14]; exact hsa.state, by show ConLecheX86.Hand.Kept.WkTab.WkAcc s.regs.r14.toBitVec; rw [h14]; exact hwK⟩ hdf ?_ ?_ ?_
  · rw [hrs]
    have k1 := StackOK.wr hstk hdd (j := 24) (n := 24) (by lia) (by lia)
    have k2 := StackOK.rd hstk hdd (j := 24) (n := 24) (by lia) (by lia)
    have e : t.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 16 = t.regs.rsp.toBitVec - BitVec.ofNat 64 24 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    exact ⟨by rw [e]; exact k2, by rw [e]; exact k1⟩
  · rw [hrs, h14]
    refine Satisfies.mono (Entails.of_eq ?_) hm
    simp only [Lr.cuts, lrCells, LSt.init, GoN.WalkCellsM, GoN.WalkCells, GoN.OldPart]
    rw [memRegion_split_top (n := 24) (by lia) hdd]
    generalize NumCells t.regs.r14.toBitVec x.ws.nst = N0
    ac_rfl
  · intro j hj s' v ho hsp' hsv' hdf' hdi' hdx' hm'
    have hrs' : s'.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp', hsp]
    have hsaved' : Kraken.X64.SysV.SavedRegs t s' := by
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hsv'
      exact ⟨g1.trans hbx, g2.trans hbp, g3.trans h12, g4.trans h13, g5.trans h14, g6.trans h15⟩
    rw [hrs, h14] at hm'
    have hrd : RdOK s'.regs.rsp.toBitVec 8 := by
      have := StackOK.rd hstk hdd (j := 0) (n := 8) (by lia) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 0 = s'.regs.rsp.toBitVec by rw [hrs']; exact BitVec.sub_zero _] at this
    have hm2 : s'.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
        (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec ⟨x.st, x.img, x.vi, { x.ws with nst := { x.ws.nst with wk := v } }, x.li⟩ ∗ R) := by
      refine Satisfies.mono (Entails.of_eq ?_) hm'
      simp only [lrCells, GoN.WalkCellsM, GoN.WalkCells, GoN.OldPart]
      rw [GoN.markLaw_wk ho.mark]
      rw [memRegion_split_top (n := 24) (d := dd) (by lia) hdd]
      generalize NumCells t.regs.r14.toBitVec { x.ws.nst with wk := v } = N0
      ac_rfl
    rw [← hrs'] at hm2
    refine runs_of_wpS_cont (s := s') (m := s'.dmem) (M := Satisfies _) hj hm2 ?_
    xstep 1
    xstep 1
    ·
      have h0 : s'.regs.rax.toBitVec = 0#64 := by
        by_cases hz : s'.regs.rax.toBitVec = 0#64
        · exact hz
        · obtain ⟨r, hr, -⟩ := ho.hit hz
          have hb : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by assumption
          rw [hr] at hb ⊢
          rw [show r = 0#32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; rfl
      refine exit_runs (fun m hm3 => ?_)
      obtain ⟨i, hi, hci⟩ : ∃ i, IsPlace i ∧ s'.regs.rcx.toBitVec = i.off := by
        obtain h | ⟨p, hp, h⟩ := ho.place h0
        · exact ⟨x.pl, G.pl, by rw [show s'.regs.rcx = s.regs.rcx from h]; exact hcx⟩
        · exact ⟨.far p, hp, h⟩
      exact Runs.mono (hmiss v i (G.far ho.ok ho.inv hi) _ ⟨hsp'.trans hsp, hsaved', hdf', hdi'.trans hdi, (congrArg UInt64.toBitVec hdx').trans hdx, hci, hg⟩ (by rw [hrs'] at hm3; exact hm3)) fun _ h => post_far h
    ·
      have hz : s'.regs.rax.toBitVec ≠ 0#64 := by
        intro hz
        have hb : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by assumption
        rw [hz] at hb
        exact absurd hb (by decide)
      obtain ⟨r, hr, hs⟩ := ho.hit hz
      have hst := Wn.Says.slot hs hdecT (other_lp (lp_of hP.ok.wf hdecT hlpT))
      have hres : s'.regs.rax.toBitVec.toNat = r.toNat := by rw [hr, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans r.isLt (by decide))
      have hgd : GoDone x t r.toNat x.st := by
        show go _ _ _ _ x.k _ _ _ = _ ∧ Fix (go _ _ _ _ x.k _ _) _ _
        rw [hP.kn]
        exact ⟨hst.1 _ ⟨hP.ok.wf2, hP.ok.wf2, Ext.refl _⟩, hst.1⟩
      xstep 1
      refine exit_runs (fun m hm3 => Runs.done ?_)
      refine lr_ret (v := ra.toBitVec) hdd ⟨x.st, x.img, x.vi, { x.ws with nst := { x.ws.nst with wk := v } }, x.li⟩ ?_ hdf' hsaved' ?_ ?_ ?_ ?_
      · show s'.regs.rsp.toBitVec + 8#64 = _
        rw [hrs']
      · show GoDone x t s'.regs.rax.toBitVec.toNat x.st
        rw [hres]; exact hgd
      · show (x.st.decodeE s'.regs.rax.toBitVec.toNat).isSome
        rw [hres]; exact hst.2
      · exact ⟨hc0.ok, hc0.vok, hc0.vacc, hc0.grow, hc0.wlen, ⟨⟨hno.num, hno.old, hno.len, hno.fresh, ho.ok⟩, hnum, hg1, hni, hold, by rw [← hnum]; exact ho.inv⟩, hc0.stamps, hc0.ext, hc0.args, hc0.lok, hc0.lacc⟩
      · rw [hrs'] at hm3; exact hm3

set_option maxHeartbeats 4000000 in
theorem head_d {k : Nat} (hk : XInfixAt WkDeepCode.code_inst_lr_go_d k) {dm dd : Nat} (ask : LookRunsAt "wk_ask") {x : LrArgs V Λ} {R : SepProp} {ra : Int64}
    {t : MachineData} (G : Given V Λ dm dd x t) (h24 : 24 ≤ dd)
    (hmiss : ∀ (w : WkSt) (i : Wn.Place), Given V Λ dm dd (x.far w i) t → ∀ s', (cuts V Λ dd (x.far w i) R ra t).pre .miss s' →
      (cuts V Λ dd (x.far w i) R ra t).mem .miss s' s'.dmem → Runs (Kraken.Labels.label! "inst_lr_go_d__visit") s' (PostL V Λ dm dd (x.far w i) R ra t)) :
    ∀ s, (Lr.cuts V Λ dd x R ra t).pre .miss s → (Lr.cuts V Λ dd x R ra t).mem .miss s s.dmem → Runs (Kraken.Labels.label! "inst_lr_go_d") s (PostL V Λ dm dd x R ra t) := by
  intro s hpre hm
  obtain ⟨hsp, hsaved, hdf, hdi, hdx, hcx⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨ko, hko⟩ : ∃ ko, XInfixAt WkDeepCode.l1 ko := by
    have h1 : XInfixAt (WkDeepCode.code_inst_lr_go_d.drop WkDeepCode.l0.length) (k + WkDeepCode.l0.length) :=
      infix_append_right (a := WkDeepCode.code_inst_lr_go_d.take WkDeepCode.l0.length) (by rw [List.take_append_drop]; exact hk)
    exact ⟨_, infix_append_left (b := (WkDeepCode.code_inst_lr_go_d.drop WkDeepCode.l0.length).drop WkDeepCode.l1.length) (show XInfixAt (WkDeepCode.l1 ++ _) _ from h1)⟩
  obtain ⟨hsa, -, -, -, -, -⟩ := id G.acc
  simp only [MachineData.noMem] at hsa
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.state
  obtain ⟨hno, hnum, hg1, hni, hold, hwi⟩ := id G.args.1.memo
  have hask : ∀ (w : WkSt), WkOK x.ws.nst.num w → WkInv (lrRest Λ.ks Λ.us x.args x.vs.length) x.args x.vs.length x.q x.st x.ws.nst.num w →
      x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → ∀ s', s'.regs.rsp = t.regs.rsp → Kraken.X64.SysV.SavedRegs t s' → s'.df = false → s'.regs.rdi = t.regs.rdi →
      s'.regs.rdx.toBitVec = keyL x t → s'.regs.rcx.toBitVec = slotL x t → (Lr.cuts V Λ dd (x.far w x.pl) R ra t).mem .miss s' s'.dmem →
      Runs (Kraken.Labels.label! "inst_lr_go_d__ask") s' (PostL V Λ dm dd x R ra t) := by
    intro w h1 h2 hg s' a1 a2 a3 a4 a5 a6 hm'
    refine Runs.mono (ask_d ask hko (G.far h1 h2 G.pl) h24 hg (fun w' i G' => hmiss w' i G') s' ⟨a1, a2, a3, a4, a5, a6⟩ hm') fun _ h => post_far h
  have hm0 : Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec (LSt.init x) ∗ R)) s.dmem := hm
  simp only [lrCells, LSt.init, GoN.WalkCellsM, GoN.WalkCells, GoN.StateCells, GoN.OldPart, NumCells, ConLecheX86.Hand.Kept.WkTab.WkCells,
    ConLecheX86.Hand.Kept.WkTab.wkHints] at hm0
  rw [← h14, ← h15, ← hsp] at hm0
  refine kn_block 0 (b := WkDeepCode.l0) (l := "inst_lr_go_d") (l' := "inst_lr_go_d__ask") hk rfl rfl ?_ s.dmem hm0
  unfold WkDeepCode.l0
  xstep 3
  ·
    refine exit_runs (fun m hm => Runs.done ?_)
    exact lr_exh ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf (any_absorb (any_absorb (any_frame hm)))
  have hg : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
    have hlt : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hlt; rw [← hsp]; exact hlt
  xstep 3
  ·
    refine exit_runs (fun m hm => hask x.ws.nst.wk hno.wk (hnum ▸ hwi) hg _ hsp hsaved hdf hdi hdx hcx ?_)
    rw [h14, h15, hsp] at hm
    simp only [Lr.cuts, LrArgs.far, lrCells, LSt.init, GoN.WalkCellsM, GoN.WalkCells, GoN.StateCells, GoN.OldPart, NumCells, ConLecheX86.Hand.Kept.WkTab.WkCells,
      ConLecheX86.Hand.Kept.WkTab.wkHints]
    xsep hm
  ·
    xstep 2
    refine wpS_nil fun m hm => ?_
    refine hask { x.ws.nst.wk with tree := Wn.numW x.ws.nst.num, ser := x.ws.nst.wk.ser + 1#32 }
      (hno.wk.hint _ _ _ hno.wk.nlen _ _ _ _) (hnum ▸ hwi) hg _ hsp hsaved hdf hdi hdx hcx ?_
    rw [h14, h15, hsp] at hm
    show Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗ (GoN.StateCells t.regs.r14.toBitVec x.lim x.top x.k ∗
        GoN.OldPart t.regs.r14.toBitVec x.wbase { x.ws with nst := { x.ws.nst with wk := { x.ws.nst.wk with tree := Wn.numW x.ws.nst.num, ser := x.ws.nst.wk.ser + 1#32 } } } ∗
        ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs ∗ GoN.MarkLaw x.mark x.lim x.ws) ∗
        Λ.cells t.regs.r15.toBitVec t.regs.r14.toBitVec x.li) ∗ R)) _
    simp only [GoN.StateCells, GoN.OldPart, NumCells, ConLecheX86.Hand.Kept.WkTab.WkCells,
      ConLecheX86.Hand.Kept.WkTab.wkHints]
    xsep hm

def PointAt : Prop := Wn.Look.LookRuns ∧ ∃ kp, XInfixAt WkDeepCode.code_wk_point kp

set_option maxHeartbeats 4000000 in
theorem point_d (hpt : PointAt) {dm dd : Nat} {x : LrArgs V Λ} {R : SepProp} {ra : Int64} {t : MachineData} (G : Given V Λ dm dd x t) (h32 : 32 ≤ dd)
    (c : LSt V Λ) {s : MachineData} (hrs : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec) (hdf : s.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t s)
    (hdx : s.regs.rdx.toBitVec = keyL x t) (hd : GoDone x t s.regs.rax.toBitVec.toNat c.st) (hdr : (c.st.decodeE s.regs.rax.toBitVec.toNat).isSome)
    (hc : LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c)
    (hm : s.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∗ R)) : Runs (Kraken.Labels.label! "wk_point") s (PostL V Λ dm dd x R ra t) := by
  obtain ⟨look, kp, hkp⟩ := hpt
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hP, hdi32, hdecT, hlpT, hdl, hcutT, -⟩ := id G.args
  obtain ⟨hsa, hva, hwW, hrA, ⟨hwT, hwK⟩, hla⟩ := id G.acc
  have hstk := G.stk
  have hdd := G.dd64
  simp only [MachineData.noMem] at hdi32 hdecT hlpT hdl hcutT hsa hva hwT hwK hla
  obtain ⟨hno, hnum, hg1, hni, hold, hwi⟩ := id hc.memo
  have hr32 : s.regs.rax.toBitVec.toNat < 2 ^ 32 := handle_lt32' hc.ok hdr
  have hres : (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = s.regs.rax.toBitVec.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt hr32
  refine Wn.Look.point_runs look hkp (ra := ra) (post := PostL V Λ dm dd x R ra t) (x := ⟨lrRest Λ.ks Λ.us x.args x.vs.length, x.args, x.vs.length, x.q, c.st, t.regs.rdi.toBitVec.toNat, t.regs.rbp.toBitVec.toNat, c.ws.nst⟩)
    (F := memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 32) ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec c.img ∗ V.cells t.regs.r14.toBitVec c.vi ∗ GoN.StateCells t.regs.r14.toBitVec x.lim x.top x.k ∗
        (((t.regs.r14.toBitVec + 532#64) ↦₃₂ c.ws.gen) ∗ ((t.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* c.ws.ws) ∗ ((t.regs.r14.toBitVec + 3840#64) ↦₆₄ c.ws.c48)) ∗
        ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs ∗ GoN.MarkLaw x.mark x.lim c.ws ∗
        Λ.cells t.regs.r15.toBitVec t.regs.r14.toBitVec c.li) ∗ R)
    ⟨hno, by rw [hnum]; exact hg1, by rw [hnum]; exact hwi, hdi32, hdl, by show s.regs.rdx.toBitVec = _; rw [hdx, hnum]⟩
    ⟨by show WrOK s.regs.r14.toBitVec 4096; rw [h14]; exact hsa.state, by show ConLecheX86.Hand.Kept.WkTab.WkAcc s.regs.r14.toBitVec; rw [h14]; exact hwK⟩
    (by show WrOK (s.regs.r14.toBitVec + oWn) (8 * wnWords); rw [h14]; exact hwT) hdf ?_ ?_ ?_ ?_
  · have hfix : Fix (go Λ.ks Λ.us x.args x.vs.length x.k (hOf t) (dOf t)) c.st s.regs.rax.toBitVec.toNat := hd.2
    have hdr' := hdr
    rw [hP.kn, ← hres] at hfix
    rw [← hres] at hdr'
    exact says_lp (decodeE_ext hc.ext hdecT) (lp_of hP.ok.wf hdecT hlpT) hfix hdr'
  · have k1 := StackOK.wr hstk hdd (j := 32) (n := 40) (by lia) (by lia)
    have k2 := StackOK.rd hstk hdd (j := 32) (n := 40) (by lia) (by lia)
    exact ⟨by rw [hrs]; exact k2, by rw [hrs]; exact k1⟩
  · rw [hrs, h14]
    refine Satisfies.mono (Entails.of_eq ?_) hm
    simp only [lrCells, GoN.WalkCellsM, GoN.WalkCells, GoN.OldPart]
    rw [memRegion_split_top (n := 32) (by lia) hdd]
    generalize NumCells t.regs.r14.toBitVec c.ws.nst = N0
    ac_rfl
  · intro s' v h1 h2 h3 hsp' hsv' hdf' hax' hm'
    refine lr_ret (v := ra.toBitVec) hdd { c with ws := { c.ws with nst := { c.ws.nst with wk := v } } } (by rw [hsp', hrs]) hdf' ?_ ?_ ?_ ?_ ?_
    · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hsv'
      exact ⟨g1.trans hbx, g2.trans hbp, g3.trans h12, g4.trans h13, g5.trans h14, g6.trans h15⟩
    · rw [hax']; exact hd
    · rw [hax']; exact hdr
    · exact ⟨hc.ok, hc.vok, hc.vacc, hc.grow, hc.wlen, ⟨⟨hno.num, hno.old, hno.len, hno.fresh, h1⟩, hnum, hg1, hni, hold, by rw [← hnum]; exact h2⟩, hc.stamps, hc.ext, hc.args, hc.lok, hc.lacc⟩
    · rw [hrs, h14] at hm'
      refine Satisfies.mono (Entails.of_eq ?_) hm'
      simp only [lrCells, GoN.WalkCellsM, GoN.WalkCells, GoN.OldPart]
      rw [GoN.markLaw_wk h3, memRegion_split_top (n := 32) (d := dd) (by lia) hdd]
      generalize NumCells t.regs.r14.toBitVec { c.ws.nst with wk := v } = N0
      ac_rfl

def outD : Program := ⸨prog|
  popq %rbx
  popq %rcx
  popq %rdx
  movq %rdx, 278921216(%r14,%rcx,8)
  movl %eax, 278921224(%r14,%rcx,8)
  jmp wk_point⸩

set_option maxHeartbeats 16000000 in
theorem out_tail (hpt : PointAt) {Q : MachineData → Prop} {n : Nat} {dm dd : Nat} {x : LrArgs V Λ}
    {R : SepProp} {ra : Int64} {t : MachineData} (G : Given V Λ dm dd x t) (c : LSt V Λ) (r : Nat) {s : MachineData}
    (hpre : ((cuts V Λ dd x R ra t).pre (.out c r)) s) {z : Program} :
    wpS (outD ++ z) Q (fun a s' => Runs a s' ((cuts V Λ dd x R ra t).Tgt (PostL V Λ dm dd x R ra t) n)) s
      (Satisfies (frameL x t ra dd ⟨0, 0, .bvar 0, 0, 0, 0⟩ 24 ∗ (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∗ R))) := by
  obtain ⟨⟨hsp, -, hbp, h12, h13, h14, h15, hdf, hg⟩, hax, hrun, hfix, hdr, hc⟩ := hpre
  obtain ⟨hP, hdi32, hdecT, hlpT, hdl, hcutT, hr13, hlim, hrsp⟩ := id G.args
  obtain ⟨hsa, hva, hwW, hrA, ⟨hwT, hwK⟩, hla⟩ := id G.acc
  have hstk := G.stk
  have hdd := G.dd64
  simp only [MachineData.noMem] at hdi32 hdecT hlpT hdl hcutT hr13 hrsp hsa hva hwT hla
  have hroom := hrsp.2
  have hr32 : r < 2 ^ 32 := handle_lt32' hc.ok hdr
  replace hwT : WrOK (s.regs.r14.toBitVec + oWn) (8 * wnWords) := by rw [h14]; exact hwT
  replace hwK : ConLecheX86.Hand.Kept.WkTab.WkAcc s.regs.r14.toBitVec := by rw [h14]; exact hwK
  have hrd : RdOK s.regs.rsp.toBitVec 32 := by
    have := StackOK.rd hstk hdd (j := 24) (n := 32) (by lia) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by rw [hsp]] at this
  have e24 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec := hsp.symm
  have e16 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hres : (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = r := by
    rw [BitVec.toNat_setWidth, hax]; exact Nat.mod_eq_of_lt hr32
  have hpw := put_num (t := t) hc (BitVec.setWidth 32 s.regs.rax.toBitVec)
  simp only [frameL, ite_true, frame3, lrCells, GoN.WalkCellsM, GoN.WalkCells]
  rw [e24, e16, e8, e0, ← h14, ← h15]
  simp only [outD, List.cons_append, List.nil_append]
  xstep 3
  refine Wn.wpS_nput (c := c.ws.nst) (i := x.pl) (e := hOf t) (d := dOf t) (F := ?F) (S := s.regs.r14.toBitVec) rfl hc.memo.1 G.pl ?hcx ?hdx hwT hwK ?hF ?_
  case hcx => rfl
  case hdx => show keyL x t = _; rw [hc.memo.2.1]
  case hF => simp only [GoN.OldPart]; xent
  xstep 1
  refine exit_runs (fun m hm => Runs.mono (point_d hpt G (by lia) { c with ws := c.ws.put x.pl (hOf t) (dOf t) (BitVec.setWidth 32 s.regs.rax.toBitVec) } ?_ hdf
    ⟨rfl, ?_, h12, ?_, h14, h15⟩ ?_ ?_ ?_ ?_ ?_) (fun _ h => Or.inl h))
  · show s.regs.rsp.toBitVec + 24#64 = _
    exact e0.symm
  · exact UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq hbp)
  · exact UInt64.toBitVec_inj.mp (h13.trans hr13.symm)
  · rfl
  · show GoDone x t s.regs.rax.toBitVec.toNat c.st
    rw [hax]; exact ⟨hrun, hfix⟩
  · show (c.st.decodeE s.regs.rax.toBitVec.toNat).isSome
    rw [hax]; exact hdr
  · exact hc.put G.pl hdi32 hdl hP.kn hdecT (lp_of hP.ok.wf hdecT hlpT) hres hfix hdr
  · rw [← e0, ← e16, ← e8, ← e24, h14, h15] at hm
    refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left
      (fold3 (r0 := t.regs.rsp.toBitVec) (a := keyL x t) (b := slotL x t) (c := t.regs.rbx.toBitVec) (by lia) hdd))) ?_
    simp only [lrCells, GoN.WalkCellsM, GoN.WalkCells, GoN.markLaw_put, GoN.OldPart, hpw]
    simp only [GoN.MemN.put]
    xsep hm

/-- The way out at its label. -/
theorem r_out {k : Nat} (hk : XInfixAt WkDeepCode.code_inst_lr_go_d k) {dm dd : Nat} (hpt : PointAt) (x : LrArgs V Λ)
    (R : SepProp) (ra : Int64) (t : MachineData) (G : Given V Λ dm dd x t) (c : LSt V Λ) (r : Nat) :
    (cuts V Λ dd x R ra t).Region (PostL V Λ dm dd x R ra t) (.out c r) := by
  xenter hk
  xstep 1
  exact out_tail hpt G (R := R) (ra := ra) c r hpre (z := [])

end ConLecheX86.F2.Prove.Walk.Lr.D
