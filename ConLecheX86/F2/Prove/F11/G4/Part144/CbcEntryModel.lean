-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.M4b.Proof.ClassRead
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Link ConLecheX86.Link.Ind
open_if_ns ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.G4.Part144.EntryModel
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.Part144

set_option autoImplicit false

/-! ## The read, at any state with a law -/

section Generic

variable {σ : Type} [IndCtx σ] [IndLaw σ]

/-- Every motive of the slot list has a key that denotes at `st`. -/
def SlotsOK (st : Store) (slots : List Ind.ClassSlot) : Prop :=
  ∀ k, Ind.ClassSlot.motive k ∈ slots → (dClassKey st k).isSome

theorem dClassKey_isSome_ext_w90 {st st' : Store} (hx : Store.Ext st st') {k : Ind.ClassKey}
    (h : (dClassKey st k).isSome) : (dClassKey st' k).isSome := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h
  rw [dClassKey_ext hx k y hy]; rfl

theorem SlotsOK.ext_w90 {st st' : Store} (hx : Store.Ext st st') {slots : List Ind.ClassSlot}
    (h : SlotsOK st slots) : SlotsOK st' slots :=
  fun k hk => dClassKey_isSome_ext_w90 hx (h k hk)

/-- The parameter count of a class: a read that keeps the state. -/
theorem classNPcOf_st_w90 {p : Ind.BlockShape} {fe : EnvV} {i : Handle} {s s' : σ} {n : Nat}
    (hrun : Ind.classNPcOf p fe i s = .ok (n, s')) : s' = s := by
  unfold Ind.classNPcOf at hrun
  by_cases hc : p.memberNames.contains i = true
  · rw [ite_eq_left hc] at hrun
    exact (AM.pure_ok hrun).2
  · rw [ite_eq_right hc] at hrun
    obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
    have e1 : (EnvV.find? fe i : AM σ (Option CInfoH)) s = .ok (EnvV.findV (IndCtx.store s) fe i, s) := rfl
    rw [e1] at h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h1)
    revert h2
    rcases EnvV.findV (IndCtx.store s) fe i with _ | c
    · intro h2; exact (AM.pure_ok h2).2
    · cases c <;> intro h2 <;> exact (AM.pure_ok h2).2

/-- Every motive's variable keeps a number below `2 ^ 29` when the binder just read goes in at a depth below it. -/
theorem motPos_low_w90 {np d : Nat} {motPos : List Nat} (hm : ∀ m ∈ motPos, np + m < 2 ^ 29) (hnd : np ≤ d) (hd : d < 2 ^ 29) :
    ∀ m ∈ motPos ++ [d - np], np + m < 2 ^ 29 := by
  intro m hmem
  simp only [List.mem_append, List.mem_singleton] at hmem
  rcases hmem with h | rfl
  · exact hm m h
  · omega

/-- **One prefix binder read**: the store grows and stays well formed, and a motive's key denotes. -/
theorem classReadSlot_ok_w90 (p : Ind.BlockShape) (fe : EnvV) (np : Nat) (motPos : List Nat) (d : Nat)
    (dom : Handle) (domP : Expr) (hm : ∀ m ∈ motPos, np + m < 2 ^ 29) {s₀ s' : σ} {r : Option Ind.ClassSlot} (hok : StateOK s₀)
    (hd : Store.decodeE (IndCtx.store s₀) dom = some domP)
    (hrun : Ind.classReadSlotF2 p fe np motPos d dom s₀ = .ok (r, s')) :
    KStep_cr' s₀ s' ∧ ∀ k, r = some (.motive k) → (dClassKey (IndCtx.store s') k).isSome := by
  simp only [Ind.classReadSlotF2] at hrun
  obtain ⟨rr, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hrr⟩ := piResult_run_cr' hok hd h1
  obtain ⟨t, s₂, h3, h4⟩ := AM.bind_ok h2
  obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_cr' h3
  by_cases htg : (tagE_cr' v == ETag.sort) = true
  · rw [ite_eq_left htg] at h4
    obtain ⟨⟨bs, e⟩, s₃, h5, h6⟩ := AM.bind_ok h4
    obtain ⟨rfl, hbs, -⟩ := piBinders_run_cr' _ hok hd h5
    obtain ⟨-, hl2⟩ := denoteEList_getLast?_cr' hbs
    dsimp only at h6
    cases hl : bs.getLast? with
    | none =>
      rw [hl] at h6
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
      exact ⟨KStep_cr'.refl hok, fun k hk => nomatch hk⟩
    | some mdom =>
    rw [hl] at h6
    obtain ⟨mdomP, -, hmd⟩ := hl2 mdom hl
    dsimp only at h6
    obtain ⟨hdh, s₄, h7, h8⟩ := AM.bind_ok h6
    obtain ⟨rfl, hhd⟩ := getAppFn_run_cr' hok hmd h7
    obtain ⟨t2, s₅, h9, h10⟩ := AM.bind_ok h8
    obtain ⟨rfl, v2, hv2, rfl⟩ := tagOf_run_cr' h9
    by_cases htc : (tagE_cr' v2 == ETag.const) = true
    · rw [ite_eq_left htc] at h10
      obtain ⟨cn, us, rfl⟩ : ∃ a b, v2 = .const a b := by cases v2 <;> simp_all [tagE_cr']
      obtain ⟨o, s₆, h11, h12⟩ := AM.bind_ok h10
      obtain ⟨rfl, ho⟩ := viewConst_run_cr' h11
      rw [ho cn us hv2] at h12
      obtain ⟨nm, ls, -, hn, hls⟩ := denote_const_inv_cr' hok.wf hv2 hhd
      dsimp only at h12
      obtain ⟨args, s₇, h13, h14⟩ := AM.bind_ok h12
      obtain ⟨rfl, hargs⟩ := getAppArgs_run_cr' hok hmd h13
      obtain ⟨k, s₈, h15, h16⟩ := AM.bind_ok h14
      obtain rfl := classNPcOf_st_w90 h15
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h16
      refine ⟨KStep_cr'.refl hok, ?_⟩
      intro key hk
      simp only [Option.some.injEq, Ind.ClassSlot.motive.injEq] at hk
      subst hk
      simp [dClassKey, hn, hls, denoteEList_take_cr' hargs]
    · rw [ite_eq_right htc] at h10
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h10
      exact ⟨KStep_cr'.refl hok, fun k hk => nomatch hk⟩
  · rw [ite_eq_right htg] at h4
    obtain ⟨p4, hro⟩ := classReadMinor_aux_cr'F2 np motPos d dom domP hm hok hd h4
    refine ⟨p4, ?_⟩
    intro k hk
    subst hk
    obtain ⟨b, -, hb⟩ := hro
    simp only [dSlot, Option.map_eq_some_iff] at hb
    obtain ⟨kP, hkP, -⟩ := hb
    rw [hkP]; rfl

/-- **The prefix binders read**: the store grows and stays well formed, and every motive's key denotes at the
store the read ends in. -/
theorem classReadSlots_ok_w90 (p : Ind.BlockShape) (fe : EnvV) (np : Nat) :
    ∀ (n : Nat) (motPos : List Nat) (d : Nat) (e : Handle) (eP : Expr) (s₀ s' : σ)
      (r : Option (List Ind.ClassSlot)), (∀ m ∈ motPos, np + m < 2 ^ 29) → np ≤ d → StateOK s₀ → Store.decodeE (IndCtx.store s₀) e = some eP →
      Ind.classReadSlotsF2 p fe np n motPos d e s₀ = .ok (r, s') →
      KStep_cr' s₀ s' ∧ ∀ slots, r = some slots → SlotsOK (IndCtx.store s') slots := by
  intro n
  induction n with
  | zero =>
    intro motPos d e eP s₀ s' r _ _ hok _ hrun
    simp only [Ind.classReadSlotsF2] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    refine ⟨KStep_cr'.refl hok, ?_⟩
    intro slots hs
    simp only [Option.some.injEq] at hs
    subst hs
    intro k hk; exact absurd hk (List.not_mem_nil)
  | succ n ih =>
    intro motPos d e eP s₀ s' r hm hnd hok hd hrun
    simp only [Ind.classReadSlotsF2] at hrun
    obtain ⟨t, s₁, h0, h1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_cr' h0
    by_cases htg : (tagE_cr' v == ETag.forallE) = true
    · rw [ite_eq_left htg] at h1
      obtain ⟨dom, body, rfl⟩ : ∃ a b, v = .forallE a b := by cases v <;> simp_all [tagE_cr']
      obtain ⟨o, s₂, h2, h3⟩ := AM.bind_ok h1
      obtain ⟨rfl, ho⟩ := viewBind_run_cr' h2
      rw [ho dom body hv] at h3
      obtain ⟨domP, bodyP, rfl, hdd, hbd⟩ := denote_forallE_inv_cr' hok.wf hv hd
      dsimp only at h3
      obtain ⟨os, s₃, h4, h5⟩ := AM.bind_ok h3
      obtain ⟨p4, hos⟩ := classReadSlot_ok_w90 p fe np motPos d dom domP hm hok hdd h4
      cases os with
      | none =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h5
        exact ⟨p4, fun slots hs => nomatch hs⟩
      | some slot =>
      dsimp only at h5
      obtain ⟨fv, s₄, h6, h7⟩ := AM.bind_ok h5
      have hd29 := (internFVarE_invF2 h6).1
      obtain ⟨p6, hfv⟩ := internFVarE_run_cr'F2 p4.p.ok (decodeE_ext p4.p.ext hdd) h6
      obtain ⟨b2, s₅, h8, h9⟩ := AM.bind_ok h7
      have hb3 : Store.decodeE (IndCtx.store s₄) body = some bodyP :=
        decodeE_ext (p4.p.ext.trans p6.p.ext) hbd
      obtain ⟨p8, hb2⟩ := instantiate1Fast_run_cr'F2 p6.p.ok hb3 hfv h8
      have p48 := p4.trans (p6.trans p8)
      obtain ⟨o2, s₆, h10, h11⟩ := AM.bind_ok h9
      obtain ⟨p10, ho2⟩ := ih _ (d + 1) b2 _ _ _ _ (by
        cases slot with
        | motive k => exact motPos_low_w90 hm hnd hd29
        | minor c n ihs => exact hm) (by omega) p8.p.ok hb2 h10
      cases o2 with
      | none =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h11
        exact ⟨p48.trans p10, fun slots hs => nomatch hs⟩
      | some rest =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h11
      refine ⟨p48.trans p10, ?_⟩
      intro slots hs
      simp only [Option.some.injEq] at hs
      subst hs
      have hrest := ho2 rest rfl
      intro k hk
      rcases List.mem_cons.mp hk with hk | hk
      · exact dClassKey_isSome_ext_w90 (p6.p.ext.trans (p8.p.ext.trans p10.p.ext)) (hos k (by rw [hk]))
      · exact hrest k hk
    · rw [ite_eq_right htg] at h1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h1
      exact ⟨KStep_cr'.refl hok, fun slots hs => nomatch hs⟩

/-- **The recursors' classes read**: the store grows and stays well formed. -/
theorem classReadRecCls_step_w90 (nP : Nat) (motPos : List Nat) :
    ∀ (recs : List Ind.RecShape) (s₀ s' : σ) (r : Option (List Nat)), StateOK s₀ →
      (∀ rc ∈ recs, (Store.decodeE (IndCtx.store s₀) rc.cvR.type).isSome) →
      Ind.classReadRecClsF2 nP motPos recs s₀ = .ok (r, s') → KStep_cr' s₀ s' := by
  intro recs
  induction recs with
  | nil =>
    intro s₀ s' r hok _ hrun
    simp only [Ind.classReadRecClsF2] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact KStep_cr'.refl hok
  | cons rc rest ih =>
    intro s₀ s' r hok hty hrun
    obtain ⟨tyP, htyP⟩ := Option.isSome_iff_exists.mp (hty rc List.mem_cons_self)
    simp only [Ind.classReadRecClsF2] at hrun
    obtain ⟨m1, s₀', hm1, hrun⟩ := AM.bind_ok hrun
    obtain ⟨rfl, rfl⟩ := addWord_run_cr' hm1
    obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨p1, ho⟩ := openPisAtFvarsF_run_cr'F2 hok htyP h1
    cases o with
    | none =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      exact p1
    | some q =>
    obtain ⟨fvs, concl⟩ := q
    obtain ⟨fvsP, conclP, -, -, hconcl⟩ := denoteOpen_some_inv_cr' ho
    have hty' : ∀ rc' ∈ rest, (Store.decodeE (IndCtx.store s₁) rc'.cvR.type).isSome := by
      intro rc' hrc'
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hty rc' (List.mem_cons_of_mem _ hrc'))
      rw [decodeE_ext p1.p.ext hy]; rfl
    dsimp only at h2
    obtain ⟨hp, s₂, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨rfl, -⟩ := fvarHead_run p1.p.ok hconcl h3
    cases hp with
    | none =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
      exact p1
    | some pv =>
    dsimp only at h4
    cases hc : Ind.classOfMotiveVar nP motPos pv with
    | none =>
      rw [hc] at h4
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
      exact p1
    | some c =>
    rw [hc] at h4
    dsimp only at h4
    obtain ⟨o2, s₃, h5, h6⟩ := AM.bind_ok h4
    have p5 := ih _ _ _ p1.p.ok hty' h5
    cases o2 with
    | none =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
      exact p1.trans p5
    | some cs =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
      exact p1.trans p5

/-- **The pre-pass**: from a well-formed store at which every recursor's type decodes, an ok run that read a
record leaves a store at which every motive's key denotes. -/
theorem classRead_ok_w90 (p : Ind.BlockShape) (fe : EnvV) (nP : Nat) (recs : List Ind.RecShape)
    {s₀ s' : σ} {rd : Ind.ClassRead} (hok : StateOK s₀)
    (hty : ∀ rc ∈ recs, (Store.decodeE (IndCtx.store s₀) rc.cvR.type).isSome)
    (hrun : Ind.classReadF2 p fe nP recs s₀ = .ok (some rd, s')) :
    SlotsOK (IndCtx.store s') rd.slots := by
  simp only [Ind.classReadF2] at hrun
  cases recs with
  | nil =>
    obtain ⟨h, -⟩ := AM.pure_ok hrun
    exact nomatch h
  | cons rc0 rest =>
  obtain ⟨ty0, hty0⟩ := Option.isSome_iff_exists.mp (hty rc0 List.mem_cons_self)
  dsimp only at hrun
  obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨p1, ho⟩ := openPisAtFvarsF_run_cr'F2 hok hty0 h1
  cases o with
  | none =>
    obtain ⟨h, -⟩ := AM.pure_ok h2
    exact nomatch h
  | some q =>
  obtain ⟨fvs, body⟩ := q
  obtain ⟨fvsP, bodyP, -, -, hbody⟩ := denoteOpen_some_inv_cr' ho
  dsimp only at h2
  obtain ⟨os, s₂, h3, h4⟩ := AM.bind_ok h2
  obtain ⟨p3, hos⟩ := classReadSlots_ok_w90 p fe nP (rc0.rP - nP) [] nP body bodyP _ _ _ (fun _ h => nomatch h) (Nat.le_refl _) p1.p.ok hbody h3
  cases os with
  | none =>
    obtain ⟨h, -⟩ := AM.pure_ok h4
    exact nomatch h
  | some slots =>
  dsimp only at h4
  obtain ⟨o2, s₃, h5, h6⟩ := AM.bind_ok h4
  have hty' : ∀ rc ∈ rc0 :: rest, (Store.decodeE (IndCtx.store s₂) rc.cvR.type).isSome := by
    intro rc hrc
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hty rc hrc)
    rw [decodeE_ext (p1.p.ext.trans p3.p.ext) hy]; rfl
  have p5 := classReadRecCls_step_w90 nP _ (rc0 :: rest) _ _ _ p3.p.ok hty' h5
  cases o2 with
  | none =>
    obtain ⟨h, -⟩ := AM.pure_ok h6
    exact nomatch h
  | some cs =>
    obtain ⟨h, rfl⟩ := AM.pure_ok h6
    simp only [Option.some.injEq] at h
    subst h
    exact SlotsOK.ext_w90 p5.p.ext (hos slots rfl)

end Generic

/-! ## At a tier -/

/-- M4b's law at a tier with an empty invariant: only
`store_set` is used. -/
@[instance_reducible] def emptyLaw_w90 (T : TierI) : @IndLaw RState T.I :=
  letI : IndCtx RState := T.I
  @IndLaw.mk RState T.I (fun _ _ _ _ => False)
    { infer := fun _ hk => False.elim hk
      ensureSort := fun _ hk => False.elim hk
      defeq := fun _ hk => False.elim hk
      whnf := fun _ hk => False.elim hk
      isEquivL := fun hk => False.elim hk
      leqL := fun hk => False.elim hk
      ccv := fun _ hk => False.elim hk
      store_set := fun s st => by rw [T.setStore_eq, T.store_eq]
      store_bump := fun s => T.store_bumpGen s
      bump := fun hk => False.elim hk
      wf := fun hk => False.elim hk
      ctx := fun hk => False.elim hk
      base := fun hk => False.elim hk
      view := fun hk => False.elim hk
      res := fun hk => False.elim hk
      grow := fun hk _ _ => False.elim hk
      kept := fun hk _ _ _ _ => False.elim hk
      recs := fun hk => False.elim hk }

/-- A handle that decodes as an expression is a live node. -/
theorem live_of_decode_w90 {st : Store} {h : Handle} {x : Expr} (hd : st.decodeE h = some x) : LiveE st h := by
  rw [Store.decodeE.eq_def] at hd
  unfold LiveE
  cases hvb : st.viewE? h with
  | none => rw [hvb] at hd; simp at hd
  | some _ => rfl

/-- Every handle of a denoting list is a live node. -/
theorem live_of_denoteEList_w90 {st : Store} :
    ∀ {hs : List Handle} {ys : List Expr}, denoteEList st hs = some ys → ∀ d ∈ hs, LiveE st d
  | [], _, _, d, hd => absurd hd List.not_mem_nil
  | h0 :: hs, ys, hys, d, hd => by
    simp only [denoteEList] at hys
    cases he : st.decodeE h0 with
    | none => simp [he] at hys
    | some x =>
    cases hes : denoteEList st hs with
    | none => simp [he, hes] at hys
    | some xs' =>
    rcases List.mem_cons.mp hd with rfl | hd
    · exact live_of_decode_w90 he
    · exact live_of_denoteEList_w90 hes d hd

/-- A key that denotes is live: its name and level list decode, and every parameter is a live node. -/
theorem keyLive_of_dClassKey_w90 {st : Store} {k : Ind.ClassKey} (h : (dClassKey st k).isSome) :
    (st.decodeN k.ind).isSome ∧ (st.decodeLs k.lvls).isSome ∧ ∀ d ∈ k.ds, LiveE st d := by
  simp only [dClassKey, Option.bind_eq_bind, Option.pure_def] at h
  cases hn : st.decodeN k.ind with
  | none => rw [hn] at h; simp at h
  | some n =>
  rw [hn] at h
  cases hl : st.decodeLs k.lvls with
  | none => rw [hl] at h; simp at h
  | some ls =>
  rw [hl] at h
  cases hds : denoteEList st k.ds with
  | none => rw [hds] at h; simp at h
  | some xs =>
  exact ⟨rfl, rfl, live_of_denoteEList_w90 hds⟩

/-- **The classes the pre-pass reads are live at the state it ends in**:
from a well-formed store at which every recursor's type is live, an ok run of `classRead` at the tier's context
that read a record `rd` leaves a state `σa` at which every class of `rd.slots` is `KeyLive` (unfolded here). -/
theorem classRead_keyLive_w90 (T : TierI) {p : Ind.BlockShape} {fe : EnvV} {nP : Nat}
    {recs : List Ind.RecShape} {σ σa : RState} {rd : Ind.ClassRead}
    (hwf : σ.store.WF) (hctx : σ.store.ctx = []) (hty : ∀ rc ∈ recs, LiveE σ.store rc.cvR.type)
    (hrun : @classReadF2 RState T.I p fe nP recs σ = .ok (some rd, σa)) :
    ∀ k ∈ Ind.ClassRead.classes rd.slots,
      (σa.store.decodeN k.ind).isSome ∧ (σa.store.decodeLs k.lvls).isSome ∧ ∀ d ∈ k.ds, LiveE σa.store d := by
  letI : IndCtx RState := T.I
  letI : IndLaw RState := emptyLaw_w90 T
  have hok : StateOK σ := ⟨by rw [T.store_eq]; exact hwf, by rw [T.store_eq]; exact hctx⟩
  have hty' : ∀ rc ∈ recs, (Store.decodeE (IndCtx.store σ) rc.cvR.type).isSome := by
    intro rc hrc
    rw [T.store_eq]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (show (σ.store.viewE? rc.cvR.type).isSome = true from hty rc hrc)
    exact ConLecheX86.Link.decodeE_isSome_of_view hwf hw
  have hs := classRead_ok_w90 p fe nP recs hok hty' hrun
  rw [T.store_eq] at hs
  intro k hk
  have hm : Ind.ClassSlot.motive k ∈ rd.slots := by
    unfold Ind.ClassRead.classes at hk
    obtain ⟨slot, hsl, he⟩ := List.mem_filterMap.mp hk
    cases slot with
    | motive k' => simp only [Option.some.injEq] at he; subst he; exact hsl
    | minor _ _ _ => exact nomatch he
  exact keyLive_of_dClassKey_w90 (hs k hm)

end ConLecheX86.F2.Prove.F11.G4.Part144.EntryModel
