import ConLecheX86.F2.Prove.Walk.WkFront
import ConLecheX86.F2.Prove.Walk.LrEnds
import ConLecheX86.F2.Prove.Walk.LrBEnds
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Hand.Kept.WkTab (WkSt WkOK)
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.Walk.GoM (frame3)

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.Wn (IsPlace WkInv NumCells keyN)
open ConLecheX86.F2.Prove.Walk.Wn.Look (LookRuns door_runs front_runs StoreRest storeCells2_top)

variable {V : Tables2} {Λ : LvSide}

def LrArgs.far (x : LrArgs V Λ) (w : WkSt) (i : Wn.Place) : LrArgs V Λ := { x with ws := { x.ws with nst := { x.ws.nst with wk := w } }, pl := i }

theorem LPre.far {x : LrArgs V Λ} {t : MachineData} (h : LPre x t) {w : WkSt} (h1 : WkOK x.ws.nst.num w)
    (h2 : WkInv (lrRest Λ.ks Λ.us x.args x.vs.length) x.args x.vs.length x.q x.st x.ws.nst.num w) (i : Wn.Place) : LPre (x.far w i) t := by
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := h.memo
  exact ⟨h.ok, h.vok, h.args, h.closed, h.kn, h.kok, h.top, h.wlen, h.wbase, ⟨⟨k1.num, k1.old, k1.len, k1.fresh, h1⟩, k2, k3, k4, k5, k2 ▸ h2⟩, h.stamps, h.lok, h.r12, h.q, h.fits⟩

theorem LOK.of_far {x : LrArgs V Λ} {w : WkSt} {i : Wn.Place} {B S : BitVec 64} {c : LSt V Λ} (h : LOK (x.far w i) B S c) : LOK x B S c :=
  ⟨h.ok, h.vok, h.vacc, h.grow, h.wlen, h.memo, h.stamps, h.ext, h.args, h.lok, h.lacc⟩

theorem lpost_far {x : LrArgs V Λ} {w : WkSt} {i : Wn.Place} {f : Store → Option (Handle × Store)} {t s : MachineData} : LPost (x.far w i) f t s ⊢ LPost x f t s :=
  SepProp.sepExists_elim fun c => SepProp.pure_elim fun h =>
    Entails.sepExists_right c (SepProp.pure_intro ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.of_far⟩)

variable [XHost]

theorem post_far {dm dd : Nat} {x : LrArgs V Λ} {w : WkSt} {i : Wn.Place} {R : SepProp} {ra : Int64} {t : MachineData} {st : MachineState}
    (h : PostL V Λ dm dd (x.far w i) R ra t st) : PostL V Λ dm dd x R ra t st := by
  obtain (⟨h1, ⟨h2, h3, h4, h5⟩, h6, h7⟩ | h) | ⟨h1, h2, h3, h4, c, h5, h6, h7⟩ := h
  · exact Or.inl (Or.inl ⟨h1, ⟨h2, h3, h4, Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ hm => Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ hm2 => Satisfies.mono (sepConj_mono_left lpost_far) hm2) hm) h5⟩, h6, h7⟩)
  · exact Or.inl (Or.inr h)
  · exact Or.inr ⟨h1, h2, h3, h4, c, h5.of_far, h6, h7⟩

theorem Given.far {dm dd : Nat} {x : LrArgs V Λ} {t : MachineData} (G : Given V Λ dm dd x t) {w : WkSt} (h1 : WkOK x.ws.nst.num w)
    (h2 : WkInv (lrRest Λ.ks Λ.us x.args x.vs.length) x.args x.vs.length x.q x.st x.ws.nst.num w) {i : Wn.Place} (hi : IsPlace i) : Given V Λ dm dd (x.far w i) t :=
  ⟨⟨G.args.1.far h1 h2 i, G.args.2⟩, G.acc, G.stk, G.dd64, G.al, G.slack, hi⟩

theorem B.Given.far {dm dd : Nat} {x : LrArgs V Λ} {t : MachineData} (G : B.Given V Λ dm dd x t) {w : WkSt} (h1 : WkOK x.ws.nst.num w)
    (h2 : WkInv (lrRest Λ.ks Λ.us x.args x.vs.length) x.args x.vs.length x.q x.st x.ws.nst.num w) {i : Wn.Place} (hi : IsPlace i) : B.Given V Λ dm dd (x.far w i) t :=
  ⟨⟨G.args.1.far h1 h2 i, G.args.2⟩, G.acc, G.stk, G.dd64, G.al, G.slack, hi⟩

set_option maxHeartbeats 4000000 in
theorem look_l {dm dd : Nat} (look : LookRuns) {ko : Nat} (hko : XInfixAt (WkCode.ol2 ++ WkCode.ol3) ko) {x : LrArgs V Λ} {R : SepProp} {ra : Int64}
    {t : MachineData} (G : Given V Λ dm dd x t) (h24 : 24 ≤ dd)
    (hmiss : ∀ (w : WkSt) (i : Wn.Place), Given V Λ dm dd (x.far w i) t → ∀ s', (cuts V Λ dd (x.far w i) R ra t).pre .miss s' →
      (cuts V Λ dd (x.far w i) R ra t).mem .miss s' s'.dmem → Runs (Kraken.Labels.label! "inst_lr_go__miss") s' (PostL V Λ dm dd (x.far w i) R ra t)) :
    ∀ s, (cuts V Λ dd x R ra t).pre .miss s → (cuts V Λ dd x R ra t).mem .miss s s.dmem → Runs (Kraken.Labels.label! "wk_over_l__look") s (PostL V Λ dm dd x R ra t) := by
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
  refine door_runs (x := ⟨lrRest Λ.ks Λ.us x.args x.vs.length, x.args, x.vs.length, x.q, x.st, t.regs.rdi.toBitVec.toNat, t.regs.rbp.toBitVec.toNat, x.ws.nst⟩)
    (F := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 24) ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗ GoN.StateCells t.regs.r14.toBitVec x.lim x.top x.k ∗
        (((t.regs.r14.toBitVec + 532#64) ↦₃₂ x.ws.gen) ∗ ((t.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* x.ws.ws) ∗ ((t.regs.r14.toBitVec + 3840#64) ↦₆₄ x.ws.c48)) ∗
        ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs ∗ GoN.MarkLaw x.mark x.lim x.ws ∗ Λ.cells t.regs.r15.toBitVec t.regs.r14.toBitVec x.li) ∗ R)
    hko look ⟨hno, by rw [hnum]; exact hg1, by rw [hnum]; exact hwi, hdi32, hdl, by show s.regs.rdx.toBitVec = _; rw [hdx, hnum]⟩
    ⟨by show WrOK s.regs.r14.toBitVec 4096; rw [h14]; exact hsa.state, by show ConLecheX86.Hand.Kept.WkTab.WkAcc s.regs.r14.toBitVec; rw [h14]; exact hwK⟩ hdf ?_ ?_ ?_
  · rw [hrs]
    have k1 := StackOK.wr hstk hdd (j := 24) (n := 24) (by lia) (by lia)
    have k2 := StackOK.rd hstk hdd (j := 24) (n := 24) (by lia) (by lia)
    have e : t.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 16 = t.regs.rsp.toBitVec - BitVec.ofNat 64 24 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    exact ⟨by rw [e]; exact k2, by rw [e]; exact k1⟩
  · rw [hrs, h14]
    refine Satisfies.mono (Entails.of_eq ?_) hm
    simp only [cuts, B.cuts, lrCells, LSt.init, GoN.WalkCellsM, GoN.WalkCells, GoN.OldPart]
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
      have g14 : s'.regs.r14.toBitVec = t.regs.r14.toBitVec := congrArg UInt64.toBitVec hsaved'.2.2.2.2.1
      have hwS : WrOK s'.regs.r14.toBitVec 4096 := by rw [g14]; exact hsa.state
      have hkn : XInfixAt WkCode.ol3 (ko + WkCode.ol2.length) := XInfixAt.append_right hko
      obtain ⟨T, hT⟩ : ∃ T : BitVec 64, T = BitVec.ofNat 64 x.img.top := ⟨_, rfl⟩
      simp only [lrCells, LSt.init, GoN.WalkCellsM, GoN.WalkCells, GoN.StateCells, GoN.OldPart, StoreCells2, NumCells, ConLecheX86.Hand.Kept.WkTab.WkCells, ConLecheX86.Hand.Kept.WkTab.wkHints] at hm3
      rw [← g14, ← hT] at hm3
      refine region_enter (M := Satisfies _) hkn (label_addr (j := 0) hkn rfl) hm3 ?_
      unfold WkCode.ol3
      refine wpS_label ?_
      xstep 5
      ·
        refine exit_runs (fun m hm => Runs.done ?_)
        obtain ⟨q, hq⟩ : ∃ q : UInt64, q = { toBitVec := T >>> 4 + 4194303#64 } := ⟨_, rfl⟩
        rw [← hq]
        refine Or.inr ⟨rfl, hsaved'.2.2.2.2.1, hsaved'.2.2.2.2.2, hdf', ⟨x.st, x.img, x.vi, { x.ws with nst := { x.ws.nst with wk := v } }, x.li⟩,
          ⟨hc0.ok, hc0.vok, hc0.vacc, hc0.grow, hc0.wlen, ⟨⟨hno.num, hno.old, hno.len, hno.fresh, ho.ok⟩, hnum, hg1, hni, hold, by rw [← hnum]; exact ho.inv⟩, hc0.stamps, hc0.ext, hc0.args, hc0.lok, hc0.lacc⟩, rfl, ?_⟩
        simp only [lrCells, GoN.WalkCellsM, GoN.WalkCells, GoN.StateCells, GoN.OldPart, StoreCells2, NumCells, ConLecheX86.Hand.Kept.WkTab.WkCells, ConLecheX86.Hand.Kept.WkTab.wkHints]
        rw [← hrs', ← g14, ← hT]
        xsep hm
      xstep 1
      refine exit_runs (fun m hm3 => ?_)
      obtain ⟨q, hq⟩ : ∃ q : UInt64, q = { toBitVec := T >>> 4 + 4194303#64 } := ⟨_, rfl⟩
      rw [← hq]
      obtain ⟨i, hi, hci⟩ : ∃ i, IsPlace i ∧ s'.regs.rcx.toBitVec = i.off := by
        obtain h | ⟨p, hp, h⟩ := ho.place h0
        · exact ⟨x.pl, G.pl, by rw [show s'.regs.rcx = s.regs.rcx from h]; exact hcx⟩
        · exact ⟨.far p, hp, h⟩
      exact Runs.mono (hmiss v i (G.far ho.ok ho.inv hi) _ ⟨hsp'.trans hsp, hsaved', hdf', hdi'.trans hdi, (congrArg UInt64.toBitVec hdx').trans hdx, hci⟩ (by
        simp only [cuts, LrArgs.far, lrCells, LSt.init, GoN.WalkCellsM, GoN.WalkCells, GoN.StateCells, GoN.OldPart, StoreCells2, NumCells, ConLecheX86.Hand.Kept.WkTab.WkCells, ConLecheX86.Hand.Kept.WkTab.wkHints]
        rw [← hrs', ← g14, ← hT]
        xsep hm3)) fun _ h => post_far h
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

theorem over_l {dm dd : Nat} (look : LookRuns) {ko : Nat} (hko : XInfixAt WkCode.code_wk_over_l ko) {x : LrArgs V Λ} {R : SepProp} {ra : Int64}
    {t : MachineData} (G : Given V Λ dm dd x t) (h24 : 24 ≤ dd)
    (hmiss : ∀ (w : WkSt) (i : Wn.Place), Given V Λ dm dd (x.far w i) t → ∀ s', (cuts V Λ dd (x.far w i) R ra t).pre .miss s' →
      (cuts V Λ dd (x.far w i) R ra t).mem .miss s' s'.dmem → Runs (Kraken.Labels.label! "inst_lr_go__miss") s' (PostL V Λ dm dd (x.far w i) R ra t)) :
    ∀ s, (cuts V Λ dd x R ra t).pre .miss s → (cuts V Λ dd x R ra t).mem .miss s s.dmem → Runs (Kraken.Labels.label! "wk_over_l") s (PostL V Λ dm dd x R ra t) := by
  intro s hpre hm
  obtain ⟨hsp, hsaved, hdf, hdi, hdx, hcx⟩ := id hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hP, -⟩ := id G.args
  obtain ⟨hsa, -⟩ := id G.acc
  obtain ⟨hno, hnum, -, -, -, hwi⟩ := id hP.memo
  have e : ∀ w : WkSt, w.mark = x.ws.nst.wk.mark → (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec ⟨x.st, x.img, x.vi, { x.ws with nst := { x.ws.nst with wk := w } }, x.li⟩ ∗ R) =
      ((t.regs.r14.toBitVec + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ (NumCells t.regs.r14.toBitVec { x.ws.nst with wk := w } ∗
        ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ StoreRest t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
          V.cells t.regs.r14.toBitVec x.vi ∗ GoN.StateCells t.regs.r14.toBitVec x.lim x.top x.k ∗
          (((t.regs.r14.toBitVec + 532#64) ↦₃₂ x.ws.gen) ∗ ((t.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* x.ws.ws) ∗ ((t.regs.r14.toBitVec + 3840#64) ↦₆₄ x.ws.c48)) ∗
          ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs ∗ GoN.MarkLaw x.mark x.lim x.ws ∗
          Λ.cells t.regs.r15.toBitVec t.regs.r14.toBitVec x.li ∗ R)) := fun w hw => by
    simp only [lrCells, GoN.WalkCellsM, GoN.WalkCells, GoN.OldPart]
    rw [GoN.markLaw_wk hw, storeCells2_top]
    generalize NumCells t.regs.r14.toBitVec { x.ws.nst with wk := w } = N0
    ac_rfl
  have hpre' : ∀ s' w, Wn.Look.Same s s' → (cuts V Λ dd (x.far w x.pl) R ra t).pre .miss s' := fun s' w h => by
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h.saved
    exact ⟨h.rsp.trans hsp, ⟨g1.trans hbx, g2.trans hbp, g3.trans h12, g4.trans h13, g5.trans h14, g6.trans h15⟩, h.df.trans hdf, h.rdi.trans hdi,
      (congrArg UInt64.toBitVec h.rdx).trans hdx, (congrArg UInt64.toBitVec h.rcx).trans hcx⟩
  have h14' : s.regs.r14.toBitVec = t.regs.r14.toBitVec := congrArg UInt64.toBitVec h14
  refine front_runs (c := x.ws.nst) (XInfixAt.append_left hko) (by rw [h14']; exact hsa.state) (by rw [h14']; exact Satisfies.mono (Entails.of_eq (e x.ws.nst.wk rfl)) hm)
    (fun s' h hm2 => ?_) (fun ac s' h hm2 => ?_)
  · rw [h14'] at hm2
    exact look_l look (XInfixAt.append_right hko) G h24 hmiss s' (hpre' s' x.ws.nst.wk h) (Satisfies.mono (Entails.of_eq (e x.ws.nst.wk rfl).symm) hm2)
  · rw [h14'] at hm2
    refine Runs.mono (hmiss { x.ws.nst.wk with acct := ac } x.pl (G.far (hno.wk.hint _ _ _ hno.wk.nlen _ ac _ _) (WkInv.hint (by rw [hnum]; exact hwi) _ _ _ _ _ ac _ _) G.pl) s' (hpre' s' _ h) ?_)
      fun _ h => post_far h
    exact Satisfies.mono (Entails.of_eq (e { x.ws.nst.wk with acct := ac } rfl).symm) hm2

set_option maxHeartbeats 4000000 in
theorem look_m {dm dd : Nat} (look : LookRuns) {ko : Nat} (hko : XInfixAt (WkCode.om2 ++ WkCode.om3) ko) {x : LrArgs V Λ} {R : SepProp} {ra : Int64}
    {t : MachineData} (G : B.Given V Λ dm dd x t) (h24 : 24 ≤ dd)
    (hmiss : ∀ (w : WkSt) (i : Wn.Place), B.Given V Λ dm dd (x.far w i) t → ∀ s', (B.cuts V Λ dd (x.far w i) R ra t).pre .miss s' →
      (B.cuts V Λ dd (x.far w i) R ra t).mem .miss s' s'.dmem → Runs (Kraken.Labels.label! "inst_lr_go_b__miss") s' (PostL V Λ dm dd (x.far w i) R ra t)) :
    ∀ s, (B.cuts V Λ dd x R ra t).pre .miss s → (B.cuts V Λ dd x R ra t).mem .miss s s.dmem → Runs (Kraken.Labels.label! "wk_over_m__look") s (PostL V Λ dm dd x R ra t) := by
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
  refine door_runs (x := ⟨lrRest Λ.ks Λ.us x.args x.vs.length, x.args, x.vs.length, x.q, x.st, t.regs.rdi.toBitVec.toNat, t.regs.rbp.toBitVec.toNat, x.ws.nst⟩)
    (F := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 24) ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗ GoN.StateCells t.regs.r14.toBitVec x.lim x.top x.k ∗
        (((t.regs.r14.toBitVec + 532#64) ↦₃₂ x.ws.gen) ∗ ((t.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* x.ws.ws) ∗ ((t.regs.r14.toBitVec + 3840#64) ↦₆₄ x.ws.c48)) ∗
        ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs ∗ GoN.MarkLaw x.mark x.lim x.ws ∗ Λ.cells t.regs.r15.toBitVec t.regs.r14.toBitVec x.li) ∗ R)
    hko look ⟨hno, by rw [hnum]; exact hg1, by rw [hnum]; exact hwi, hdi32, hdl, by show s.regs.rdx.toBitVec = _; rw [hdx, hnum]⟩
    ⟨by show WrOK s.regs.r14.toBitVec 4096; rw [h14]; exact hsa.state, by show ConLecheX86.Hand.Kept.WkTab.WkAcc s.regs.r14.toBitVec; rw [h14]; exact hwK⟩ hdf ?_ ?_ ?_
  · rw [hrs]
    have k1 := StackOK.wr hstk hdd (j := 24) (n := 24) (by lia) (by lia)
    have k2 := StackOK.rd hstk hdd (j := 24) (n := 24) (by lia) (by lia)
    have e : t.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 16 = t.regs.rsp.toBitVec - BitVec.ofNat 64 24 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    exact ⟨by rw [e]; exact k2, by rw [e]; exact k1⟩
  · rw [hrs, h14]
    refine Satisfies.mono (Entails.of_eq ?_) hm
    simp only [cuts, B.cuts, lrCells, LSt.init, GoN.WalkCellsM, GoN.WalkCells, GoN.OldPart]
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
      have g14 : s'.regs.r14.toBitVec = t.regs.r14.toBitVec := congrArg UInt64.toBitVec hsaved'.2.2.2.2.1
      have hwS : WrOK s'.regs.r14.toBitVec 4096 := by rw [g14]; exact hsa.state
      have hkn : XInfixAt WkCode.om3 (ko + WkCode.om2.length) := XInfixAt.append_right hko
      obtain ⟨T, hT⟩ : ∃ T : BitVec 64, T = BitVec.ofNat 64 x.img.top := ⟨_, rfl⟩
      simp only [lrCells, LSt.init, GoN.WalkCellsM, GoN.WalkCells, GoN.StateCells, GoN.OldPart, StoreCells2, NumCells, ConLecheX86.Hand.Kept.WkTab.WkCells, ConLecheX86.Hand.Kept.WkTab.wkHints] at hm3
      rw [← g14, ← hT] at hm3
      refine region_enter (M := Satisfies _) hkn (label_addr (j := 0) hkn rfl) hm3 ?_
      unfold WkCode.om3
      refine wpS_label ?_
      xstep 5
      ·
        refine exit_runs (fun m hm => Runs.done ?_)
        obtain ⟨q, hq⟩ : ∃ q : UInt64, q = { toBitVec := T >>> 4 + 4194303#64 } := ⟨_, rfl⟩
        rw [← hq]
        refine Or.inr ⟨rfl, hsaved'.2.2.2.2.1, hsaved'.2.2.2.2.2, hdf', ⟨x.st, x.img, x.vi, { x.ws with nst := { x.ws.nst with wk := v } }, x.li⟩,
          ⟨hc0.ok, hc0.vok, hc0.vacc, hc0.grow, hc0.wlen, ⟨⟨hno.num, hno.old, hno.len, hno.fresh, ho.ok⟩, hnum, hg1, hni, hold, by rw [← hnum]; exact ho.inv⟩, hc0.stamps, hc0.ext, hc0.args, hc0.lok, hc0.lacc⟩, rfl, ?_⟩
        simp only [lrCells, GoN.WalkCellsM, GoN.WalkCells, GoN.StateCells, GoN.OldPart, StoreCells2, NumCells, ConLecheX86.Hand.Kept.WkTab.WkCells, ConLecheX86.Hand.Kept.WkTab.wkHints]
        rw [← hrs', ← g14, ← hT]
        xsep hm
      xstep 1
      refine exit_runs (fun m hm3 => ?_)
      obtain ⟨q, hq⟩ : ∃ q : UInt64, q = { toBitVec := T >>> 4 + 4194303#64 } := ⟨_, rfl⟩
      rw [← hq]
      obtain ⟨i, hi, hci⟩ : ∃ i, IsPlace i ∧ s'.regs.rcx.toBitVec = i.off := by
        obtain h | ⟨p, hp, h⟩ := ho.place h0
        · exact ⟨x.pl, G.pl, by rw [show s'.regs.rcx = s.regs.rcx from h]; exact hcx⟩
        · exact ⟨.far p, hp, h⟩
      exact Runs.mono (hmiss v i (G.far ho.ok ho.inv hi) _ ⟨hsp'.trans hsp, hsaved', hdf', hdi'.trans hdi, (congrArg UInt64.toBitVec hdx').trans hdx, hci⟩ (by
        simp only [B.cuts, LrArgs.far, lrCells, LSt.init, GoN.WalkCellsM, GoN.WalkCells, GoN.StateCells, GoN.OldPart, StoreCells2, NumCells, ConLecheX86.Hand.Kept.WkTab.WkCells, ConLecheX86.Hand.Kept.WkTab.wkHints]
        rw [← hrs', ← g14, ← hT]
        xsep hm3)) fun _ h => post_far h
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

theorem over_m {dm dd : Nat} (look : LookRuns) {ko : Nat} (hko : XInfixAt WkCode.code_wk_over_m ko) {x : LrArgs V Λ} {R : SepProp} {ra : Int64}
    {t : MachineData} (G : B.Given V Λ dm dd x t) (h24 : 24 ≤ dd)
    (hmiss : ∀ (w : WkSt) (i : Wn.Place), B.Given V Λ dm dd (x.far w i) t → ∀ s', (B.cuts V Λ dd (x.far w i) R ra t).pre .miss s' →
      (B.cuts V Λ dd (x.far w i) R ra t).mem .miss s' s'.dmem → Runs (Kraken.Labels.label! "inst_lr_go_b__miss") s' (PostL V Λ dm dd (x.far w i) R ra t)) :
    ∀ s, (B.cuts V Λ dd x R ra t).pre .miss s → (B.cuts V Λ dd x R ra t).mem .miss s s.dmem → Runs (Kraken.Labels.label! "wk_over_m") s (PostL V Λ dm dd x R ra t) := by
  intro s hpre hm
  obtain ⟨hsp, hsaved, hdf, hdi, hdx, hcx⟩ := id hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hP, -⟩ := id G.args
  obtain ⟨hsa, -⟩ := id G.acc
  obtain ⟨hno, hnum, -, -, -, hwi⟩ := id hP.memo
  have e : ∀ w : WkSt, w.mark = x.ws.nst.wk.mark → (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec ⟨x.st, x.img, x.vi, { x.ws with nst := { x.ws.nst with wk := w } }, x.li⟩ ∗ R) =
      ((t.regs.r14.toBitVec + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ (NumCells t.regs.r14.toBitVec { x.ws.nst with wk := w } ∗
        ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ StoreRest t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
          V.cells t.regs.r14.toBitVec x.vi ∗ GoN.StateCells t.regs.r14.toBitVec x.lim x.top x.k ∗
          (((t.regs.r14.toBitVec + 532#64) ↦₃₂ x.ws.gen) ∗ ((t.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* x.ws.ws) ∗ ((t.regs.r14.toBitVec + 3840#64) ↦₆₄ x.ws.c48)) ∗
          ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs ∗ GoN.MarkLaw x.mark x.lim x.ws ∗
          Λ.cells t.regs.r15.toBitVec t.regs.r14.toBitVec x.li ∗ R)) := fun w hw => by
    simp only [lrCells, GoN.WalkCellsM, GoN.WalkCells, GoN.OldPart]
    rw [GoN.markLaw_wk hw, storeCells2_top]
    generalize NumCells t.regs.r14.toBitVec { x.ws.nst with wk := w } = N0
    ac_rfl
  have hpre' : ∀ s' w, Wn.Look.Same s s' → (B.cuts V Λ dd (x.far w x.pl) R ra t).pre .miss s' := fun s' w h => by
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h.saved
    exact ⟨h.rsp.trans hsp, ⟨g1.trans hbx, g2.trans hbp, g3.trans h12, g4.trans h13, g5.trans h14, g6.trans h15⟩, h.df.trans hdf, h.rdi.trans hdi,
      (congrArg UInt64.toBitVec h.rdx).trans hdx, (congrArg UInt64.toBitVec h.rcx).trans hcx⟩
  have h14' : s.regs.r14.toBitVec = t.regs.r14.toBitVec := congrArg UInt64.toBitVec h14
  refine front_runs (c := x.ws.nst) (XInfixAt.append_left hko) (by rw [h14']; exact hsa.state) (by rw [h14']; exact Satisfies.mono (Entails.of_eq (e x.ws.nst.wk rfl)) hm)
    (fun s' h hm2 => ?_) (fun ac s' h hm2 => ?_)
  · rw [h14'] at hm2
    exact look_m look (XInfixAt.append_right hko) G h24 hmiss s' (hpre' s' x.ws.nst.wk h) (Satisfies.mono (Entails.of_eq (e x.ws.nst.wk rfl).symm) hm2)
  · rw [h14'] at hm2
    refine Runs.mono (hmiss { x.ws.nst.wk with acct := ac } x.pl (G.far (hno.wk.hint _ _ _ hno.wk.nlen _ ac _ _) (WkInv.hint (by rw [hnum]; exact hwi) _ _ _ _ _ ac _ _) G.pl) s' (hpre' s' _ h) ?_)
      fun _ h => post_far h
    exact Satisfies.mono (Entails.of_eq (e { x.ws.nst.wk with acct := ac } rfl).symm) hm2

end ConLecheX86.F2.Prove.Walk.Lr
