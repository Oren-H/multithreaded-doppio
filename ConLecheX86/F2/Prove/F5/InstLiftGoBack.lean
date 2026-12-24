import ConLecheX86.F2.Prove.F5.InstLiftGoCuts
import ConLecheX86.F2.Prove.Walk.WholeCall
import ConLecheX86.Prove.F5.InstLiftGoROut
import ConLecheX86.Prove.F5.InstLiftGoRMiss

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW OutcomeW wpS_callW)

namespace ConLecheX86.F2.Prove.F5.InstLift

open ConLecheX86.Prove.Walk (isSome_ext lbrCut_ext_view view_of_isSome kids_app kids_lam kids_forallE kids_letE)
open ConLecheX86.Prove.F5.InstLift (VsOK)

/-! ## The model -/

theorem ilwE_again {vs : Array Handle} {x : Handle} {c : Nat} {st : Store} {r : Handle} {st1 : Store} (hwf : st.WF) (hvs : VsOK st vs) (hd : (st.decodeE x).isSome)
    (hrun : ilwE vs x c st = some (r, st1)) {st2 : Store} (hx : Ext st1 st2) (hwf2 : st2.WF) : ilwE vs x c st2 = some (r, st2) := by
  obtain ⟨v, hv⟩ := view_of_isSome hd
  rw [ilwE] at hrun ⊢
  split at hrun
  · rename_i hcut
    cases hrun
    rw [lbrCut_ext_view hx hv, if_pos hcut]
  · rename_i hcut
    have hg := ilw_grows vs x c st r st1 hwf hvs hd hrun
    rw [lbrCut_ext_view (hg.2.1.trans hx) hv, if_neg hcut]
    exact ilw_rewalk vs x c st r st1 hwf hvs hd hrun st2 hx hwf2

theorem ilwE_same {vs : Array Handle} {x : Handle} {c : Nat} {st st2 : Store} (hx : Ext st st2) (hd : (st.decodeE x).isSome) (hc : lbrCut st x c = false) (h : ilw vs x c st2 = ilw vs x c st) :
    ilwE vs x c st2 = ilwE vs x c st := by
  obtain ⟨v, hv⟩ := view_of_isSome hd
  rw [ilwE_go hc, ilwE_go (by rw [lbrCut_ext_view hx hv]; exact hc), h]

section
variable {vs : Array Handle} {h c : Nat} {st st1 st2 st3 : Store}

theorem back_app1 {f a : Nat} (hv : st.viewE? h = some (.app f a)) (hwf : st.WF) (hx : Ext st st2) (hc : lbrCut st f c = false) (e : ilw vs f c st2 = ilw vs f c st) : ilw vs h c st2 = ilw vs h c st := by
  have e1 := ilwE_same hx (kids_app hwf hv).1 hc e
  conv => lhs; rw [ilw, hx.viewE? hv]
  conv => rhs; rw [ilw, hv]
  simp only [e1]

theorem back_app2 {f a f' : Nat} (hv : st.viewE? h = some (.app f a)) (hwf : st.WF) (hvs : VsOK st vs) (h1 : ilwE vs f c st = some (f', st1)) (hx : Ext st1 st2) (hwf2 : st2.WF)
    (hc : lbrCut st1 a c = false) (e : ilw vs a c st2 = ilw vs a c st1) : ilw vs h c st2 = ilw vs h c st := by
  obtain ⟨k1, k2⟩ := kids_app hwf hv
  have g1 := ilwE_grows vs hwf hvs k1 h1
  have e2 := ilwE_same hx (isSome_ext g1.2.1 k2) hc e
  conv => lhs; rw [ilw, (g1.2.1.trans hx).viewE? hv]
  conv => rhs; rw [ilw, hv]
  simp only [h1, ilwE_again hwf hvs k1 h1 hx hwf2, e2]

theorem back_bin1 {ty b : Nat} (hv : st.viewE? h = some (.lam ty b) ∨ st.viewE? h = some (.forallE ty b)) (hwf : st.WF) (hx : Ext st st2) (hc : lbrCut st ty c = false)
    (e : ilw vs ty c st2 = ilw vs ty c st) : ilw vs h c st2 = ilw vs h c st := by
  rcases hv with hv | hv
  · have e1 := ilwE_same hx (kids_lam hwf hv).1 hc e
    conv => lhs; rw [ilw, hx.viewE? hv]
    conv => rhs; rw [ilw, hv]
    simp only [e1]
  · have e1 := ilwE_same hx (kids_forallE hwf hv).1 hc e
    conv => lhs; rw [ilw, hx.viewE? hv]
    conv => rhs; rw [ilw, hv]
    simp only [e1]

theorem back_bin2 {ty b ty' : Nat} (hv : st.viewE? h = some (.lam ty b) ∨ st.viewE? h = some (.forallE ty b)) (hwf : st.WF) (hvs : VsOK st vs) (hc1 : c < satLbr)
    (h1 : ilwE vs ty c st = some (ty', st1)) (hx : Ext st1 st2) (hwf2 : st2.WF) (hc : lbrCut st1 b (c + 1) = false) (e : ilw vs b (c + 1) st2 = ilw vs b (c + 1) st1) :
    ilw vs h c st2 = ilw vs h c st := by
  rcases hv with hv | hv
  · obtain ⟨k1, k2⟩ := kids_lam hwf hv
    have g1 := ilwE_grows vs hwf hvs k1 h1
    have e2 := ilwE_same hx (isSome_ext g1.2.1 k2) hc e
    conv => lhs; rw [ilw, (g1.2.1.trans hx).viewE? hv]
    conv => rhs; rw [ilw, hv]
    simp only [h1, ilwE_again hwf hvs k1 h1 hx hwf2, if_pos hc1, e2]
  · obtain ⟨k1, k2⟩ := kids_forallE hwf hv
    have g1 := ilwE_grows vs hwf hvs k1 h1
    have e2 := ilwE_same hx (isSome_ext g1.2.1 k2) hc e
    conv => lhs; rw [ilw, (g1.2.1.trans hx).viewE? hv]
    conv => rhs; rw [ilw, hv]
    simp only [h1, ilwE_again hwf hvs k1 h1 hx hwf2, if_pos hc1, e2]

theorem back_let1 {ty v b : Nat} (hv : st.viewE? h = some (.letE ty v b)) (hwf : st.WF) (hx : Ext st st2) (hc : lbrCut st ty c = false) (e : ilw vs ty c st2 = ilw vs ty c st) :
    ilw vs h c st2 = ilw vs h c st := by
  have e1 := ilwE_same hx (kids_letE hwf hv).1 hc e
  conv => lhs; rw [ilw, hx.viewE? hv]
  conv => rhs; rw [ilw, hv]
  simp only [e1]

theorem back_let2 {ty v b ty' : Nat} (hv : st.viewE? h = some (.letE ty v b)) (hwf : st.WF) (hvs : VsOK st vs) (h1 : ilwE vs ty c st = some (ty', st1)) (hx : Ext st1 st2) (hwf2 : st2.WF)
    (hc : lbrCut st1 v c = false) (e : ilw vs v c st2 = ilw vs v c st1) : ilw vs h c st2 = ilw vs h c st := by
  obtain ⟨k1, k2, -⟩ := kids_letE hwf hv
  have g1 := ilwE_grows vs hwf hvs k1 h1
  have e2 := ilwE_same hx (isSome_ext g1.2.1 k2) hc e
  conv => lhs; rw [ilw, (g1.2.1.trans hx).viewE? hv]
  conv => rhs; rw [ilw, hv]
  simp only [h1, ilwE_again hwf hvs k1 h1 hx hwf2, e2]

theorem back_let3 {ty v b ty' v' : Nat} (hv : st.viewE? h = some (.letE ty v b)) (hwf : st.WF) (hvs : VsOK st vs) (hc1 : c < satLbr) (h1 : ilwE vs ty c st = some (ty', st1))
    (h2 : ilwE vs v c st1 = some (v', st3)) (hx : Ext st3 st2) (hwf2 : st2.WF) (hc : lbrCut st3 b (c + 1) = false) (e : ilw vs b (c + 1) st2 = ilw vs b (c + 1) st3) :
    ilw vs h c st2 = ilw vs h c st := by
  obtain ⟨k1, k2, k3⟩ := kids_letE hwf hv
  have g1 := ilwE_grows vs hwf hvs k1 h1
  have hvs1 : VsOK st1 vs := hvs.mono g1.2.1
  have k2' := isSome_ext g1.2.1 k2
  have g2 := ilwE_grows vs g1.1 hvs1 k2' h2
  have e3 := ilwE_same hx (isSome_ext (g1.2.1.trans g2.2.1) k3) hc e
  conv => lhs; rw [ilw, ((g1.2.1.trans g2.2.1).trans hx).viewE? hv]
  conv => rhs; rw [ilw, hv]
  simp only [h1, h2, ilwE_again hwf hvs k1 h1 (g2.2.1.trans hx) hwf2, ilwE_again g1.1 hvs1 k2' h2 hx hwf2, if_pos hc1, e3]

theorem back_proj {sn i y : Nat} (hv : st.viewE? h = some (.proj sn i y)) (hwf : st.WF) (hx : Ext st st2) (hc : lbrCut st y c = false) (e : ilw vs y c st2 = ilw vs y c st) :
    ilw vs h c st2 = ilw vs h c st := by
  have e1 := ilwE_same hx (ConLecheX86.Prove.Walk.kids_proj hwf hv).2 hc e
  conv => lhs; rw [ilw, hx.viewE? hv]
  conv => rhs; rw [ilw, hv]
  simp only [e1]

end

end ConLecheX86.F2.Prove.F5.InstLift

namespace ConLecheX86.F2.Prove.F5.InstLift.Go

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift ConLecheX86.Prove.F5.InstLift.Go

variable [XHost]

def LiftOwn {V : Tables2} (dd : Nat) (x : GoArgs V) (c : Nat) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  st.pc = Kraken.Labels.label! "wk_own_full" ∧ st.data.regs.r14 = t.regs.r14 ∧ st.data.regs.r15 = t.regs.r15 ∧ st.data.df = false ∧ Kept t st.data ∧
    ∃ ls : LS V, LS.OK x t.regs.r14.toBitVec ls ∧ ilw x.vs (hOf t) c ls.st = ilw x.vs (hOf t) c x.st ∧
      (st.data.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ (LSCells x t ls ∗ R))

abbrev GoOwn {V : Tables2} (dd : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop := LiftOwn dd x (cOf t) R ra t st

abbrev EdgeOwn {V : Tables2} (dd : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop := LiftOwn dd x satLbr R ra t st

abbrev OutW (V : Tables2) (m dd : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop := OutcomeW (instLiftGoC V m dd) (GoOwn dd) dd x R ra t st

abbrev OutE (V : Tables2) (m dd : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop := OutcomeW (instLiftGoEC V m dd) (EdgeOwn dd) dd x R ra t st

abbrev MetGo (V : Tables2) (m dd : Nat) : Prop := MeetsW (instLiftGoC V m dd) (GoOwn dd) dd (Kraken.Labels.label! "inst_lift_go")

abbrev MetEdge (V : Tables2) (m dd : Nat) : Prop := MeetsW (instLiftGoEC V m dd) (EdgeOwn dd) dd (Kraken.Labels.label! "inst_lift_go_e")

theorem LS.OK.sub {V : Tables2} {x : GoArgs V} {S : BitVec 64} {ls ls' : LS V} (hls : LS.OK x S ls)
    (h : LS.OK (⟨ls.st, ls.img, ls.vi, ls.ws, x.wbase, ls.gen, x.lim, x.cs, x.top⟩ : GoArgs V) S ls') : LS.OK x S ls' :=
  ⟨h.img, h.vok, h.vacc, ConLecheX86.Prove.Store.Grow2.comp hls.grow h.grow, Ext.trans hls.ext h.ext, h.len, hls.memo.trans h.memo, h.stamps,
    fun k hk h3 h4 => (hls.live k hk h3 h4).trans (h.live k hk h3 h4)⟩

omit [XHost] in
theorem grant_up (r : BitVec 64) {dd : Nat} (h48 : 48 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) dd =
      memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 32#64) 8 ∗ memRegion (r - 40#64) 8 ∗
        memRegion (r - 48#64) 8 ∗ memRegion (r - 48#64 - BitVec.ofNat 64 (dd - 48)) (dd - 48) := by
  rw [ig_region5 r (by lia) hd, ig_go_room r h48 hd]

theorem LiftOwn.up {V : Tables2} {dd : Nat} {x : GoArgs V} {ls : LS V} {c c0 c' y : Nat} {F R : SepProp} {ra ra' : Int64} {t u : MachineData} {m : DataMem} {st : MachineState}
    (h : LiftOwn (dd - 48) (⟨ls.st, ls.img, ls.vi, ls.ws, x.wbase, ls.gen, x.lim, x.cs, x.top⟩ : GoArgs V) c0 F ra' (callEntry { u with dmem := m } ra') st)
    (hls : LS.OK x t.regs.r14.toBitVec ls) (h48 : 48 ≤ dd) (hd : dd < 2 ^ 64) (h14 : u.regs.r14 = t.regs.r14) (h15 : u.regs.r15 = t.regs.r15) (hk : Kept t u)
    (hsp : u.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64) (hy : u.regs.rdi.toBitVec.toNat = y) (hc : c0 = c')
    (hF : F ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗
      memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 40#64) 8 ∗ R)
    (hrun : ∀ st2 : Store, Ext ls.st st2 → st2.WF → ilw x.vs y c' st2 = ilw x.vs y c' ls.st → ilw x.vs (hOf t) c st2 = ilw x.vs (hOf t) c x.st) : LiftOwn dd x c R ra t st := by
  obtain ⟨h1, h2, h3, h4, h5, ls', hls', hr', hm⟩ := h
  have e14 : (callEntry { u with dmem := m } ra').regs.r14 = t.regs.r14 := h14
  have e15 : (callEntry { u with dmem := m } ra').regs.r15 = t.regs.r15 := h15
  have ersp : (callEntry { u with dmem := m } ra').regs.rsp.toBitVec = t.regs.rsp.toBitVec - 48#64 := by
    rw [callEntry_rsp]
    show u.regs.rsp.toBitVec - 8#64 = _
    rw [hsp]; bv_omega
  have ey : hOf (callEntry { u with dmem := m } ra') = y := hy
  rw [e14] at hls'
  rw [ey, hc] at hr'
  refine ⟨h1, h2.trans h14, h3.trans h15, h4, ⟨h5.1.trans hk.1, h5.2.1.trans hk.2.1, h5.2.2.1.trans hk.2.2.1, h5.2.2.2.trans hk.2.2.2⟩, ls', hls.sub hls', hrun ls'.st hls'.ext hls'.img.wf hr', ?_⟩
  have ec : LSCells (⟨ls.st, ls.img, ls.vi, ls.ws, x.wbase, ls.gen, x.lim, x.cs, x.top⟩ : GoArgs V) (callEntry { u with dmem := m } ra') ls' = LSCells x t ls' := by
    unfold LSCells
    rw [e14, e15]
  rw [ec, ersp] at hm
  rw [grant_up _ h48 hd]
  refine Satisfies.mono ?_ hm
  refine entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_right hF))) ?_
  generalize LSCells x t ls' = N
  exact Entails.of_eq (by ac_rfl)

theorem own_out {V : Tables2} {dd : Nat} {x : GoArgs V} {c : Nat} {R : SepProp} {ra : Int64} {t s : MachineData} {P : SepProp} {T : MachineState → Prop} (ls : LS V)
    (hT : ∀ st, LiftOwn dd x c R ra t st → T st) (hls : LS.OK x t.regs.r14.toBitVec ls) (hst : ls.st = x.st) (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false)
    (hk : Kept t s) (hP : P ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ (LSCells x t ls ∗ R)) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "wk_own_full") s (Satisfies P) :=
  exit_runs fun _ hm => Runs.done (hT _ ⟨rfl, h14, h15, hdf, hk, ls, hls, by rw [hst], Satisfies.mono hP hm⟩)

omit [XHost] in
theorem frame_down {p r a b1 b2 b3 b4 b5 : BitVec 64} {R : SepProp} (hr : r = p + 40#64) :
    ((p + 40#64) ↦₆₄ a) ∗ ((p + 32#64) ↦₆₄ b1) ∗ ((p + 24#64) ↦₆₄ b2) ∗ ((p + 16#64) ↦₆₄ b3) ∗ ((p + 8#64) ↦₆₄ b4) ∗ (p ↦₆₄ b5) ∗ R ⊢
      (r ↦₆₄ a) ∗ memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 32#64) 8 ∗ memRegion (r - 40#64) 8 ∗ R := by
  subst hr
  rw [show p + 40#64 - 8#64 = p + 32#64 by bv_omega, show p + 40#64 - 16#64 = p + 24#64 by bv_omega, show p + 40#64 - 24#64 = p + 16#64 by bv_omega,
    show p + 40#64 - 32#64 = p + 8#64 by bv_omega, show p + 40#64 - 40#64 = p by bv_omega]
  exact sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (pointsTo64_memRegion _ _))))))

omit [XHost] in
theorem frame_mid {p r a b1 b2 b3 b4 b5 : BitVec 64} {R : SepProp} (hr : r = p + 16#64) :
    ((p - 24#64) ↦₆₄ b5) ∗ ((p - 16#64) ↦₆₄ b4) ∗ ((p - 8#64) ↦₆₄ b3) ∗ ((p + 16#64) ↦₆₄ a) ∗ ((p + 8#64) ↦₆₄ b1) ∗ (p ↦₆₄ b2) ∗ R ⊢
      (r ↦₆₄ a) ∗ memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 32#64) 8 ∗ memRegion (r - 40#64) 8 ∗ R := by
  subst hr
  rw [show p + 16#64 - 8#64 = p + 8#64 by bv_omega, show p + 16#64 - 16#64 = p by bv_omega, show p + 16#64 - 24#64 = p - 8#64 by bv_omega,
    show p + 16#64 - 32#64 = p - 16#64 by bv_omega, show p + 16#64 - 40#64 = p - 24#64 by bv_omega]
  refine entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))))) ?_
  exact Entails.of_eq (by ac_rfl)

omit [XHost] in
theorem frame_top {p r a b1 b2 b3 b4 b5 : BitVec 64} {R : SepProp} (hr : r = p) :
    ((p - 40#64) ↦₆₄ b5) ∗ ((p - 32#64) ↦₆₄ b4) ∗ ((p - 24#64) ↦₆₄ b3) ∗ ((p - 16#64) ↦₆₄ b2) ∗ ((p - 8#64) ↦₆₄ b1) ∗ (p ↦₆₄ a) ∗ R ⊢
      (r ↦₆₄ a) ∗ memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 32#64) 8 ∗ memRegion (r - 40#64) 8 ∗ R := by
  subst hr
  refine entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (pointsTo64_memRegion _ _)))))) ?_
  exact Entails.of_eq (by ac_rfl)

theorem wpS_callD {α : Type} {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp} {e : Int64}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    {c : Contract α} {X : α → SepProp → Int64 → MachineData → MachineState → Prop} {d : Nat} (hc : MeetsW c X d e) {x : α} {F : SepProp} (hd : 8 + d < 2 ^ 64)
    (hmem : P ⊢ memRegion (s.regs.get64 .rsp - 8) 8 ∗ (memRegion (s.regs.get64 .rsp - 8 - BitVec.ofNat 64 d) d ∗ (c.pre x (callEntry s 0).noMem ∗ F)))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false) (hargs : c.args x (callEntry s 0).noMem)
    (hret : ∀ s' : MachineData, c.res x (callEntry s 0).noMem (afterCall s s').noMem → wpS rest Q E (afterCall s s') (Satisfies
        (memRegion (s.regs.get64 .rsp - 8) 8 ∗ (memRegion (s.regs.get64 .rsp - 8 - BitVec.ofNat 64 d) d ∗ (c.post x (callEntry s 0).noMem (afterCall s s').noMem ∗ F)))))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), c.ends x (callEntry s ra).noMem a' s'.noMem → (s'.dmem ⊨ anyHeap ∗ F) → E a' s')
    (hway : ∀ (m : Mem 64) (ra : Int64) (st : MachineState), X x F ra (callEntry { s with dmem := m } ra) st → E st.pc st.data)
    (hacc : c.acc x (callEntry s 0).noMem) (hstk : StackAt d (s.regs.get64 .rsp - 8)) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (Satisfies P) := by
  have hcarve := room_carve (s.regs.get64 .rsp) (Nat.le_refl (8 + d)) hd
  have e0 : 8 + d - 8 - d = 0 := by lia
  have e1 : memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 (8 + d)) (8 + d - 8 - d) ∗ F = F := by rw [e0, memRegion_zero, emp_sepConj]
  rw [e0, memRegion_zero, sepConj_emp] at hcarve
  refine wpS_callW htgt hc (D := 8 + d) (Nat.le_refl _) hd ?_ hal hdf hargs (fun s' hres => ?_) hend (fun m ra st h => ?_) hacc hstk
  · rw [hcarve, sepConj_assoc]; exact hmem
  · rw [hcarve, sepConj_assoc]; exact hret s' hres
  · rw [e1] at h
    exact hway m ra st h

end ConLecheX86.F2.Prove.F5.InstLift.Go

namespace ConLecheX86.F2.Prove.F5.InstLift

variable [XHost]

structure Callees (V : Tables2) (mk dd : Nat) : Prop where
  keep : TablesKeep2 V
  decl : ConLecheX86.F2.Prove.Walk.VDecl V
  go : 48 ≤ dd → Go.MetGo V mk (dd - 48)
  edge : 48 ≤ dd → Go.MetEdge V mk (dd - 48)
  loose : ∀ dd', (ConLecheX86.F2.Prove.Walk.LiftLoose.liftLooseKC V mk dd').Meets (dd' + 16)
    (Kraken.Labels.label! "lift_loose")
  app : (ConLecheX86.F2.Prove.Store.binC Store.mkApp2).Meets mk (Kraken.Labels.label! "st_mk_app")
  lam : (ConLecheX86.F2.Prove.Store.binC Store.mkLam2).Meets mk (Kraken.Labels.label! "st_mk_lam")
  pi : (ConLecheX86.F2.Prove.Store.binC Store.mkForallE2).Meets mk (Kraken.Labels.label! "st_mk_pi")
  bvar : (ConLecheX86.F2.Prove.Store.mkBVarVC V).Meets mk (Kraken.Labels.label! "st_mk_bvar")
  lett : (ConLecheX86.F2.Prove.Store.mkLetVC V).Meets mk (Kraken.Labels.label! "st_mk_let")
  proj : (ConLecheX86.F2.Prove.Store.mkProjVC V).Meets mk (Kraken.Labels.label! "st_mk_proj")
  room : 32 ≤ mk
  look : Walk.Wn.Key.KLookRuns

end ConLecheX86.F2.Prove.F5.InstLift
