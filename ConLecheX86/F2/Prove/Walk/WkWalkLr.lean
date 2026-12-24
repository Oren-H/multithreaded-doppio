import ConLecheX86.F2.Prove.Walk.WkWalk
import ConLecheX86.F2.Prove.Walk.WkBackLC
import ConLecheX86.F2.Prove.Walk.LrC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.Store
open ConLecheX86.Hand.Kept.WkTab (DoorW doorWords doorCellsE doorReg doorT door_in door_out door_acc)

namespace ConLecheX86.F2.Prove.Walk.Lr
open ConLecheX86.F2.Prove.Walk.Wn (NumCells numW oWn wpS_words)

variable [XHost]

/-- The one cut: the entry. -/
def wlcuts (V : Tables2) (Λ : LvSide) (en : BitVec 32) (dm dd : Nat) (x : LrArgs (doorT V en) Λ) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Unit where
  lab _ := "wk_walk_l"
  pre _ s := s.regs = t.regs ∧ s.df = false
  mem _ _ := Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((lrDC (doorT V en) Λ en dm dd).pre x t.noMem ∗ R))
  meas _ _ := 0

def lrWRest {V : Tables2} {Λ : LvSide} (S B : BitVec 64) (x : LrArgs V Λ) : SepProp :=
  StoreCells2 B S x.img ∗ V.cells S x.vi ∗ Λ.cells B S x.li ∗ ((S + 448#64) ↦₆₄ x.top) ∗ ((S + 456#64) ↦₆₄ BitVec.ofNat 64 x.k) ∗
    ((S + 532#64) ↦₃₂ x.ws.gen) ∗ ((S + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* x.ws.ws) ∗ ((S + 3840#64) ↦₆₄ x.ws.c48) ∗
    ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs ∗
    ((S + 3640#64) ↦₃₂ numW x.ws.nst.num) ∗ ((S + 3644#64) ↦₃₂ numW x.ws.nst.old) ∗ ((S + 3648#64) ↦₆₄ ConLecheX86.Hand.Kept.wnStep) ∗ ((S + oWn) ↦₆₄* x.ws.nst.wn) ∗
    ((S + 3896#64) ↦₃₂ x.ws.nst.wk.tree) ∗ ((S + 3900#64) ↦₃₂ x.ws.nst.wk.turn) ∗ ((S + 3936#64) ↦₆₄ x.ws.nst.wk.acct) ∗ ((S + 3944#64) ↦₆₄ x.ws.nst.wk.took) ∗ ((S + 3912#64) ↦₃₂ x.ws.nst.wk.kept) ∗ ((S + 3904#64) ↦₃₂ x.ws.nst.wk.ser) ∗ ((S + 3908#64) ↦₃₂ x.ws.nst.wk.ents) ∗
    ((S + ConLecheX86.Hand.Kept.WkTab.oNd) ↦₆₄* x.ws.nst.wk.nodes) ∗
    ((S + ConLecheX86.Hand.Kept.WkTab.oWk1) ↦₆₄* x.ws.nst.wk.tab.take (2 * ConLecheX86.Hand.Kept.WkTab.wkFront)) ∗
    ((S + ConLecheX86.Hand.Kept.WkTab.oWk) ↦₆₄* x.ws.nst.wk.tab.drop (2 * ConLecheX86.Hand.Kept.WkTab.wkFront))

theorem lrW_open {V : Tables2} {Λ : LvSide} (dm dd : Nat) (x : LrArgs V Λ) (t : MachineData) :
    (lrWC V Λ dm dd).pre x t = ((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ (((t.regs.r14.toBitVec + 96#64) ↦₆₄ x.ws.nst.wk.mark) ∗ lrWRest t.regs.r14.toBitVec t.regs.r15.toBitVec x) := by
  show StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    (GoN.StateCells t.regs.r14.toBitVec x.lim x.top x.k ∗ GoN.OldPart t.regs.r14.toBitVec x.wbase x.ws ∗
      ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs) ∗ Λ.cells t.regs.r15.toBitVec t.regs.r14.toBitVec x.li = _
  unfold lrWRest GoN.StateCells GoN.OldPart NumCells ConLecheX86.Hand.Kept.WkTab.WkCells ConLecheX86.Hand.Kept.WkTab.wkHints
  ac_rfl

def LrArgs.under {V : Tables2} {en : BitVec 32} {Λ : LvSide} (x : LrArgs (doorT V en) Λ) : LrArgs V Λ where
  st := x.st
  img := x.img
  vi := x.vi
  As := x.As
  vs := x.vs
  top := x.top
  k := x.k
  E := x.E
  ws := x.ws
  wbase := x.wbase
  gen := x.gen
  lim := x.lim
  mi := x.mi
  q := x.q
  b := x.b
  r := x.r
  pl := x.pl
  mark := x.mark
  li := x.li

omit [XHost] in
theorem lrD_cells {V : Tables2} {en : BitVec 32} {Λ : LvSide} (x : LrArgs (doorT V en) Λ) (B S : BitVec 64) (st : Model.Store) (img : StoreImg2) (vi : V.Img) (ws : GoN.MemN) (li : Λ.Img) :
    lrCellsW x B S ⟨st, img, vi, ws, li⟩ = doorCellsE S en ∗ lrCellsW x.under B S ⟨st, img, vi, ws, li⟩ := by
  obtain ⟨W, hW⟩ : ∃ W : SepProp, W = (GoN.StateCells S x.lim x.top x.k ∗ GoN.OldPart S x.wbase ws ∗ ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs) := ⟨_, rfl⟩
  show StoreCells2 B S img ∗ (doorCellsE S en ∗ V.cells S vi) ∗ (GoN.StateCells S x.lim x.top x.k ∗ GoN.OldPart S x.wbase ws ∗ ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs) ∗ Λ.cells B S li =
    doorCellsE S en ∗ (StoreCells2 B S img ∗ V.cells S vi ∗ (GoN.StateCells S x.lim x.top x.k ∗ GoN.OldPart S x.wbase ws ∗ ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs) ∗ Λ.cells B S li)
  rw [← hW]
  generalize doorCellsE S en = D
  ac_rfl

omit [XHost] in
theorem LPre.under {V : Tables2} {en : BitVec 32} {Λ : LvSide} {x : LrArgs (doorT V en) Λ} {t : MachineData} (h : LPre x t) : LPre x.under t :=
  ⟨h.ok, h.vok, h.args, h.closed, h.kn, h.kok, h.top, h.wlen, h.wbase, h.memo, h.stamps, h.lok, h.r12, h.q, h.fits⟩

omit [XHost] in
theorem LPre.regs {V : Tables2} {Λ : LvSide} {x : LrArgs V Λ} {t t' : MachineData} (h : LPre x t) (h12 : t'.regs.r12 = t.regs.r12) (hbp : t'.regs.rbp = t.regs.rbp) : LPre x t' :=
  ⟨h.ok, h.vok, h.args, h.closed, h.kn, h.kok, h.top, h.wlen, h.wbase, h.memo, h.stamps, h.lok, by rw [h12]; exact h.r12, h.q, by rw [hbp]; exact h.fits⟩

omit [XHost] in
theorem LOK.over {V : Tables2} {en : BitVec 32} {Λ : LvSide} {x : LrArgs (doorT V en) Λ} {n : Nat} {B S : BitVec 64} {c : LSt V Λ} (h : LOK (x.under.at n) B S c) :
    LOK (x.at n) B S (⟨c.st, c.img, c.vi, c.ws, c.li⟩ : LSt (doorT V en) Λ) :=
  ⟨h.ok, h.vok, h.vacc, h.grow, h.wlen, h.memo, h.stamps, h.ext, h.args, h.lok, h.lacc⟩

omit [XHost] in
theorem lrD_post {V : Tables2} {en : BitVec 32} {Λ : LvSide} {x : LrArgs (doorT V en) Λ} {f : Model.Store → Option (Model.Handle × Model.Store)} {t s : MachineData} :
    LPostD en x.under f t s ∗ doorCellsE t.regs.r14.toBitVec en ⊢ LPostD en x f t s := by
  unfold LPostD
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun c => ?_
  rw [sepConj_assoc]
  refine pure_elim fun h => ?_
  refine Entails.sepExists_right (⟨c.st, c.img, c.vi, c.ws, c.li⟩ : LSt (doorT V en) Λ) (entails_trans (Entails.of_eq ?_) (pure_intro ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.over⟩, h.2⟩))
  rw [lrD_cells, sepConj_comm]

omit [XHost] in
theorem LOK.at_num {V : Tables2} {Λ : LvSide} {x : LrArgs V Λ} {B S : BitVec 64} {c : LSt V Λ} (h : LOK x B S c) : LOK (x.at c.ws.nst.num) B S c := by
  have hn : c.ws.nst.num = x.gen.toNat := h.memo.2.1
  have e : BitVec.ofNat 32 c.ws.nst.num = x.gen := by rw [hn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  unfold LrArgs.at
  rw [e]
  exact ⟨h.ok, h.vok, h.vacc, h.grow, h.wlen, h.memo, h.stamps, h.ext, h.args, h.lok, h.lacc⟩

omit [XHost] in
theorem lrW_D {V : Tables2} {en : BitVec 32} {Λ : LvSide} {x : LrArgs V Λ} (hx : x.gen.toNat = x.ws.nst.num) {f : Model.Store → Option (Model.Handle × Model.Store)} {t s : MachineData} :
    LPostW x f t s ⊢ LPostD en x f t s :=
  sepExists_elim fun c => pure_elim fun h => Entails.sepExists_right c (pure_intro ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.at_num⟩, Or.inl (h.1.2.2.2.memo.2.1.trans hx)⟩)

theorem lrD_outcome {V : Tables2} {en : BitVec 32} {Λ : LvSide} {dm dd : Nat} {x : LrArgs (doorT V en) Λ} {R : SepProp} {ra : Int64} {t : MachineData} {st : MachineState}
    (h : (lrDC V Λ en dm dd).Outcome dd x.under (doorCellsE t.regs.r14.toBitVec en ∗ R) ra t st) : (lrDC (doorT V en) Λ en dm dd).Outcome dd x R ra t st := by
  rcases h with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, hr⟩ | ⟨he, hany⟩
  · refine Or.inl ⟨hpc, ⟨h1, h2, h3, Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Satisfies.mono ?_ h) h) hmem⟩, hk, hr⟩
    show (LPostD en x.under _ _ _ ∗ _) ∗ (doorCellsE t.regs.r14.toBitVec en ∗ R) ⊢ (LPostD en x _ _ _ ∗ _) ∗ R
    refine entails_trans (Entails.of_eq ?_) (sepConj_mono_left (sepConj_mono_left lrD_post))
    ac_rfl
  · refine Or.inr ⟨he, Satisfies.mono ?_ hany⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)

set_option maxHeartbeats 2000000 in
theorem r_markL {V : Tables2} {en : BitVec 32} {Λ : LvSide} {dm dd : Nat} {k : Nat} (hk : XInfixAt WkDeepCode.code_wk_walk_l k)
    (hgo : Whole.MeetsW (lrGoC V Λ dm dd) (lrX dd) dd (Kraken.Labels.label! "inst_lr_go")) (hold : (lrWC V Λ dm dd).Meets dd (Kraken.Labels.label! "inst_lr_was")) (hback : WkBackL V Λ en dm dd)
    (hdd : dd < 2 ^ 64) (x : LrArgs (doorT V en) Λ) (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (lrDC (doorT V en) Λ en dm dd).args x t.noMem) (hacc : (lrDC (doorT V en) Λ en dm dd).acc x t.noMem)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hstk : StackOK dd t) (i : Unit) :
    (wlcuts V Λ en dm dd x R ra t).Region ((lrDC (doorT V en) Λ en dm dd).Outcome dd x R ra t) i := by
  xenter hk
  obtain ⟨hr, hdf⟩ := hpre
  obtain ⟨tr, tz, tst, tdf, tm⟩ := t
  obtain ⟨sr, sz, sst, sdf, sm⟩ := s
  simp only at hr hdf
  subst hr
  have hwS : WrOK sr.r14.toBitVec 4096 := hacc.1.1.1
  obtain ⟨w1, w2, w3, w4, w5, -, -⟩ := door_acc hwS
  have hargsW : (lrWC V Λ dm dd).args x.under (MachineData.noMem ⟨sr, tz, tst, tdf, tm⟩) := ⟨hargs.1.1.under, hargs.1.2⟩
  have hargsD : (lrDC V Λ en dm dd).args x.under (MachineData.noMem ⟨sr, tz, tst, tdf, tm⟩) := ⟨hargsW, hargs.2⟩
  have hgen : x.under.gen.toNat = x.under.ws.nst.num := hargsW.1.memo.2.1.symm
  have hopen : lrCellsW x.under sr.r15.toBitVec sr.r14.toBitVec (LSt.init x.under) =
      ((sr.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ (((sr.r14.toBitVec + 96#64) ↦₆₄ x.ws.nst.wk.mark) ∗ lrWRest sr.r14.toBitVec sr.r15.toBitVec x.under) := lrW_open dm dd x.under (MachineData.noMem ⟨sr, tz, tst, tdf, tm⟩)
  show wpS _ _ _ _ (Satisfies ((sr.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (sr.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((lrCellsW x sr.r15.toBitVec sr.r14.toBitVec (LSt.init x) ∗
    ((sr.rsp.toBitVec + 40#64) ↦₆₄ sr.rdi.toBitVec)) ∗ R)))
  rw [show lrCellsW x sr.r15.toBitVec sr.r14.toBitVec (LSt.init x) = _ from lrD_cells x _ _ x.st x.img x.vi x.ws x.li,
    show lrCellsW x.under sr.r15.toBitVec sr.r14.toBitVec ⟨x.st, x.img, x.vi, x.ws, x.li⟩ = _ from hopen]
  unfold doorCellsE
  generalize hG : lrWRest sr.r14.toBitVec sr.r15.toBitVec x.under = G
  generalize hN : ((sr.rsp.toBitVec + 40#64) ↦₆₄ sr.rdi.toBitVec) = N
  refine wpS_conseq (M' := Satisfies (((sr.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (sr.rsp.toBitVec - BitVec.ofNat 64 dd) dd) ∗ (doorReg sr.r14.toBitVec ∗ (((sr.r14.toBitVec + 4020#64) ↦₃₂ en) ∗
    ((sr.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((sr.r14.toBitVec + 96#64) ↦₆₄ x.ws.nst.wk.mark) ∗ G ∗ N ∗ R)))) (fun m hm => Satisfies.mono (Entails.of_eq (by ac_rfl)) hm) ?_
  refine wpS_words fun w => ?_
  unfold doorWords
  xrun hk
  ·
    refine exit_runs (fun m' hm' => ?_)
    refine jmp_tail (c := lrWC V Λ dm dd) (C := lrDC (doorT V en) Λ en dm dd) hold (y := x.under) (x := x) (F := (doorWords sr.r14.toBitVec w ∗ ((sr.r14.toBitVec + 4020#64) ↦₃₂ en)) ∗ N) (R := R) (ra := ra)
      (t := ⟨sr, tz, tst, tdf, tm⟩) ?_ ?_ Kept.intro ?_ ?_ (Nat.le_of_lt hdd) ?_ ?_ ?_ ?_
      (fun u => ?_) (fun _ _ => trivial) (fun _ _ h => ?_) (fun _ h => Or.inl h)
    · rfl
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact hdf
    · exact hal
    rotate_left
    · exact ⟨hargsW.1.regs rfl rfl, hargsW.2⟩
    · exact hacc.1
    · exact hstk
    · show LPostW x.under _ _ _ ∗ ((doorWords sr.r14.toBitVec w ∗ ((sr.r14.toBitVec + 4020#64) ↦₃₂ en)) ∗ N) ⊢ LPostD en x _ _ _ ∗ _
      rw [hN]
      refine entails_trans (sepConj_mono (lrW_D (en := en) hgen) (sepConj_mono_left (sepConj_mono_left (door_in _ _)))) ?_
      rw [← sepConj_assoc]
      exact sepConj_mono_left lrD_post
    · exact h
    show m' ⊨ (sr.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (sr.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ (lrCellsW x.under sr.r15.toBitVec sr.r14.toBitVec (LSt.init x.under) ∗
      (((doorWords sr.r14.toBitVec w ∗ ((sr.r14.toBitVec + 4020#64) ↦₃₂ en)) ∗ N) ∗ R))
    rw [hopen, hG]
    unfold doorWords
    xsep hm'
  ·
    rename_i hc
    have hle : x.lim.toNat ≤ x.ws.nst.wk.mark.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hc; exact hc
    refine exit_runs (fun m' hm' => ?_)
    refine jmp_tailW (c := lrGoC V Λ dm dd) (X := lrX dd) (C := lrDC (doorT V en) Λ en dm dd) hgo (y := x.under.marked x.ws.nst.wk.mark) (x := x)
      (F := (doorWords sr.r14.toBitVec (doorAtL ⟨sr, tz, tst, tdf, tm⟩ w) ∗ ((sr.r14.toBitVec + 4020#64) ↦₃₂ en)) ∗ N) (R := R) (ra := ra)
      (t := ⟨sr, tz, tst, tdf, tm⟩) ?_ ?_ Kept.intro ?_ ?_ (Nat.le_of_lt hdd) ?_ ?_ ?_ ?_
      (fun u => ?_) (fun _ _ => trivial) (fun _ _ h => ?_) (fun _ h => Or.inl h) (fun st hb => ?_)
    · rfl
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact hdf
    · exact hal
    rotate_left
    · exact ⟨(hargsW.1.marked _).regs rfl rfl, hargsW.2⟩
    · exact hacc.1
    · exact hstk
    · refine entails_trans (sepConj_mono_left (lrW_post (V := V) (Λ := Λ) (dm := dm) (dd := dd) (x := x.under) (t := MachineData.noMem ⟨sr, tz, tst, tdf, tm⟩) (s := u))) ?_
      show LPostW x.under _ _ _ ∗ ((doorWords sr.r14.toBitVec _ ∗ ((sr.r14.toBitVec + 4020#64) ↦₃₂ en)) ∗ N) ⊢ LPostD en x _ _ _ ∗ _
      rw [hN]
      refine entails_trans (sepConj_mono (lrW_D (en := en) hgen) (sepConj_mono_left (sepConj_mono_left (door_in _ _)))) ?_
      rw [← sepConj_assoc]
      exact sepConj_mono_left lrD_post
    · exact h
    rotate_left
    · show m' ⊨ (sr.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (sr.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((lrGoC V Λ dm dd).pre (x.under.marked x.ws.nst.wk.mark) (MachineData.noMem ⟨sr, tz, tst, tdf, tm⟩) ∗
        (((doorWords sr.r14.toBitVec (doorAtL ⟨sr, tz, tst, tdf, tm⟩ w) ∗ ((sr.r14.toBitVec + 4020#64) ↦₃₂ en)) ∗ N) ∗ R))
      rw [show (lrGoC V Λ dm dd).pre (x.under.marked x.ws.nst.wk.mark) (MachineData.noMem ⟨sr, tz, tst, tdf, tm⟩) = _ from (lrW_pre (V := V) (Λ := Λ) (x := x.under) (dm := dm) (dd := dd) hle).symm]
      show m' ⊨ (sr.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (sr.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ (lrCellsW x.under sr.r15.toBitVec sr.r14.toBitVec (LSt.init x.under) ∗
        (((doorWords sr.r14.toBitVec (doorAtL ⟨sr, tz, tst, tdf, tm⟩ w) ∗ ((sr.r14.toBitVec + 4020#64) ↦₃₂ en)) ∗ N) ∗ R))
      rw [hopen, hG]
      unfold doorWords doorAtL
      xsep hm'
    ·
      rw [show st.pc = Kraken.Labels.label! "wk_back" from hb.1]
      refine Runs.mono (hback x.under R ra ⟨sr, tz, tst, tdf, tm⟩ w st hargsD hacc hstk hdd hal ?_) fun st' h => Or.inl (lrD_outcome h)
      rw [← hN, sepConj_assoc, sepConj_assoc] at hb
      exact hb

theorem walkL_meets {V : Tables2} {en : BitVec 32} {Λ : LvSide} {dm dd : Nat} {k : Nat} (hk : XInfixAt WkDeepCode.code_wk_walk_l k)
    (hgo : Whole.MeetsW (lrGoC V Λ dm dd) (lrX dd) dd (Kraken.Labels.label! "inst_lr_go")) (hold : (lrWC V Λ dm dd).Meets dd (Kraken.Labels.label! "inst_lr_was")) (hback : WkBackL V Λ en dm dd) :
    (lrDC (doorT V en) Λ en dm dd).Meets dd (Kraken.Labels.label! "wk_walk_l") := by
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (wlcuts V Λ en dm dd x R ra t).runs_label (fun i => r_markL hk hgo hold hback hdd x R ra t hargs hacc hal hstk i) () rfl ⟨rfl, hdf⟩ hmem
  · exact Contract.Meets.of_large hdd _

end ConLecheX86.F2.Prove.Walk.Lr
