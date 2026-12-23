import ConLecheX86.F2.Prove.F11.Iota.MinorsFromModel
import ConLecheX86.Prove.F11.G0.StripModel
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.StreamNestedModel
import ConLecheX86.M4b.Proof.Install
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.Iota.RecOfBase
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.RecOfMinors
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Iota
open ConLecheX86.Prove.F11.G0.StripModel (stripP stripP_zero stripP_ne stripP_bind stripP_body_view
  stripPis_ok bindT bindT_some)
open ConLecheX86.F2.Prove.F11.StreamNested (am_bind_ok_inv tagOf_inv getAppFn_state getAppArgs_state)
open ConLecheX86.Prove.F11.Dread (appArgsP appArgsP_app appArgsP_not getAppArgs_run)
open ConLecheX86.F2.Prove.F11.Iota.MinorsFrom (minorsFrom_lt minorsFrom_ge)

set_option linter.unusedSectionVars false

/-! ## Pure facts of the strip and of a spine -/

section Pure

variable {st : Store}

theorem stripP_facts (hwf : st.WF) : ∀ (tg n : Nat) {h : Handle} {p : List Handle × Handle},
    stripP st tg n h = some p → p.1.length = n ∧ ∀ t ∈ p.1, LiveE st t
  | _, 0, h, p, hp => by
    rw [stripP_zero] at hp
    cases hp
    exact ⟨rfl, by simp⟩
  | tg, n + 1, h, p, hp => by
    cases hv : st.viewE? h with
    | none => simp [stripP, hv] at hp
    | some v =>
      cases hb : bindT tg v with
      | none => rw [stripP_ne hv hb] at hp; cases hp
      | some tb =>
        obtain ⟨t, b⟩ := tb
        rw [stripP_bind hv hb] at hp
        cases hq : stripP st tg n b with
        | none => rw [hq] at hp; cases hp
        | some q =>
          rw [hq] at hp
          simp only [Option.map_some, Option.some.injEq] at hp
          cases hp
          obtain ⟨hlen, hlive⟩ := stripP_facts hwf tg n hq
          refine ⟨by simp [hlen], fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · rcases bindT_some hb with rfl | rfl
            · exact (ConLecheX86.Prove.F11.echild2 hwf hv (Or.inr (Or.inl rfl))).1
            · exact (ConLecheX86.Prove.F11.echild2 hwf hv (Or.inr (Or.inr rfl))).1
          · exact hlive x hx

/-- **Every argument of a spine is live**. -/
theorem appArgsP_live (hwf : st.WF) : ∀ (h : Handle), LiveE st h → ∀ a ∈ appArgsP st h, LiveE st a := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro hl a ha
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
    cases v with
    | app f b =>
      obtain ⟨hf, hb, hfh, hbh⟩ := ConLecheX86.Prove.F11.echild2 hwf hv (Or.inl rfl)
      have hlt : f < h := by simp only [Handle] at hfh ⊢; omega
      rw [appArgsP_app hv hlt] at ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ih f hlt hf a ha
      · rw [List.mem_singleton.mp ha]; exact hb
    | _ =>
      rw [appArgsP_not (by intro f a h; cases h.symm.trans hv)] at ha
      simp at ha

end Pure

/-! ## The readers that only read -/

section Readers

variable {σ : Type} [IndCtx σ]

theorem viewBind_inv {h : Handle} {s s' : σ} {r : Option (Handle × Handle)}
    (hr : (viewBind h : AM σ (Option (Handle × Handle))) s = .ok (r, s')) : s' = s := by
  have e : (viewBind h : AM σ (Option (Handle × Handle))) s =
      (match (IndCtx.store s).viewE? h with
        | some (.lam t b) | some (.forallE t b) => pure (some (t, b))
        | _ => pure none : AM σ (Option (Handle × Handle))) s := rfl
  rw [e] at hr
  cases hv : (IndCtx.store s).viewE? h with
  | none => rw [hv] at hr; cases hr; rfl
  | some v => rw [hv] at hr; cases v <;> (cases hr; rfl)

theorem viewBVar_inv {h : Handle} {s s' : σ} {r : Option Nat}
    (hr : (viewBVar h : AM σ (Option Nat)) s = .ok (r, s')) : s' = s := by
  have e : (viewBVar h : AM σ (Option Nat)) s =
      (match (IndCtx.store s).viewE? h with
        | some (.bvar i) => pure (some i)
        | _ => pure none : AM σ (Option Nat)) s := rfl
  rw [e] at hr
  cases hv : (IndCtx.store s).viewE? h with
  | none => rw [hv] at hr; cases hr; rfl
  | some v => rw [hv] at hr; cases v <;> (cases hr; rfl)

theorem viewConst_inv {h : Handle} {s s' : σ} {r : Option (Handle × Handle)}
    (hr : (viewConst h : AM σ (Option (Handle × Handle))) s = .ok (r, s')) : s' = s := by
  have e : (viewConst h : AM σ (Option (Handle × Handle))) s =
      (match (IndCtx.store s).viewE? h with
        | some (.const n us) => pure (some (n, us))
        | _ => pure none : AM σ (Option (Handle × Handle))) s := rfl
  rw [e] at hr
  cases hv : (IndCtx.store s).viewE? h with
  | none => rw [hv] at hr; cases hr; rfl
  | some v => rw [hv] at hr; cases v <;> (cases hr; rfl)

/-- **`piTele` only reads.** -/
theorem piTele_state (F : Nat) (h : Handle) {s s' : σ} {r : Nat × Handle}
    (hr : (piTele F h : AM σ (Nat × Handle)) s = .ok (r, s')) : s' = s := by
  induction F generalizing h r s' with
  | zero => cases hr
  | succ F ih =>
    unfold piTele at hr
    obtain ⟨g, s1, h1, h2⟩ := am_bind_ok_inv hr
    obtain ⟨e1, -⟩ := tagOf_inv h1
    subst e1
    split at h2
    · obtain ⟨o, s2, h3, h4⟩ := am_bind_ok_inv h2
      have e2 := viewBind_inv h3
      subst e2
      split at h4
      · cases h4
      · obtain ⟨p, s3, h5, h6⟩ := am_bind_ok_inv h4
        have e3 := ih _ h5
        subst e3
        cases h6; rfl
    · cases h2; rfl

/-- **`isMinorAt` only reads** (at a position inside the prefix: there `exprGetD` interns nothing). -/
theorem isMinorAt_state {pre : List Handle} {mot q : Nat} {s s' : σ} {b : Bool}
    (hq : q < pre.length) (hr : (isMinorAtF2 pre mot q : AM σ Bool) s = .ok (b, s')) : s' = s := by
  unfold isMinorAtF2 at hr
  obtain ⟨d, s1, h1, h2⟩ := am_bind_ok_inv hr
  have e1 : s1 = s := by
    unfold exprGetDF2 at h1
    rw [List.getElem?_eq_getElem hq] at h1
    cases h1; rfl
  subst e1
  obtain ⟨t, s2, h3, h4⟩ := am_bind_ok_inv h2
  have e2 := piTele_state _ _ h3
  subst e2
  obtain ⟨hd, s3, h5, h6⟩ := am_bind_ok_inv h4
  have e3 := getAppFn_state _ _ h5
  subst e3
  obtain ⟨g, s4, h7, h8⟩ := am_bind_ok_inv h6
  obtain ⟨e4, -⟩ := tagOf_inv h7
  subst e4
  split at h8
  · obtain ⟨o, s5, h9, h10⟩ := am_bind_ok_inv h8
    have e5 := viewBVar_inv h9
    subst e5
    split at h10
    · cases h10
    · split at h10 <;> (cases h10; rfl)
  · cases h8; rfl

end Readers

/-! ## Piece 1: the positions `minorsFrom` answers -/

section Minors

variable [I : IndCtx RState]

theorem minorsFrom_inv : ∀ (n : Nat) {pre : List Handle} {mot q : Nat} {σ σ' : RState} {qs : List Nat},
    pre.length - q ≤ n → (minorsFromF2 pre mot q : AM RState (List Nat)) σ = .ok (qs, σ') →
    σ' = σ ∧ ∀ x ∈ qs, q ≤ x ∧ x < pre.length
  | 0, pre, mot, q, σ, σ', qs, hn, hr => by
    rw [minorsFrom_ge (by omega) σ] at hr
    cases hr
    exact ⟨rfl, by simp⟩
  | n + 1, pre, mot, q, σ, σ', qs, hn, hr => by
    by_cases hq : q < pre.length
    · rw [minorsFrom_lt hq] at hr
      obtain ⟨b, s1, h1, h2⟩ := am_bind_ok_inv hr
      have e1 := isMinorAt_state hq h1
      subst e1
      obtain ⟨rest, s2, h3, h4⟩ := am_bind_ok_inv h2
      obtain ⟨e2, hmem⟩ := minorsFrom_inv n (by omega) h3
      subst e2
      split at h4
      · cases h4
        refine ⟨rfl, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨Nat.le_refl _, hq⟩
        · exact ⟨by have := (hmem x hx).1; omega, (hmem x hx).2⟩
      · cases h4
        exact ⟨rfl, fun x hx => ⟨by have := (hmem x hx).1; omega, (hmem x hx).2⟩⟩
    · rw [minorsFrom_ge hq σ] at hr
      cases hr
      exact ⟨rfl, by simp⟩

end Minors

/-! ## The `exprDropVars` over the major premise's parameters: the one step that writes -/

@[instance_reducible] private def noLaw [I : IndCtx RState]
    (hset : ∀ (s : RState) (st : Store), IndCtx.store (IndCtx.setStore s st) = st)
    (hbump : ∀ (s : RState), IndCtx.store (IndCtx.bumpGen s) = IndCtx.store s) :
    ConLecheX86.Link.Ind.IndLaw RState where
  KOK := fun _ _ _ _ => False
  spec := by
    constructor <;> intros <;>
      first | trivial | exact hset _ _ | exact hbump _ | exact False.elim (by assumption)

theorem dropVarsList_ext [I : IndCtx RState]
    (hset : ∀ (s : RState) (st : Store), IndCtx.store (IndCtx.setStore s st) = st)
    (hbump : ∀ (s : RState), IndCtx.store (IndCtx.bumpGen s) = IndCtx.store s)
    (n : Nat) :
    ∀ (as : List Handle) {s s' : RState} {ps : List Handle}, (IndCtx.store s).WF →
      (∀ a ∈ as, LiveE (IndCtx.store s) a) →
      (as.mapM (exprDropVarsF2 n) : AM RState (List Handle)) s = .ok (ps, s') →
      (IndCtx.store s).Ext (IndCtx.store s') ∧ (IndCtx.store s').WF
  | [], s, s', ps, hwf, _, hr => by
    simp only [List.mapM_nil] at hr
    cases hr
    exact ⟨Store.Ext.refl _, hwf⟩
  | a :: as, s, s', ps, hwf, hl, hr => by
    haveI := noLaw hset hbump
    simp only [List.mapM_cons] at hr
    obtain ⟨b, s1, h1, h2⟩ := am_bind_ok_inv hr
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hl a (List.mem_cons_self ..))
    obtain ⟨eP, heP⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeE_isSome_of_view hwf hw)
    obtain ⟨hp, -⟩ := ConLecheX86.Link.Ind.exprDropVars_runF2 n ⟨hwf⟩ heP h1
    obtain ⟨bs, s2, h3, h4⟩ := am_bind_ok_inv h2
    obtain ⟨hx2, hwf2⟩ := dropVarsList_ext hset hbump n as hp.ok.wf
      (fun a' ha' => (hl a' (List.mem_cons_of_mem _ ha')).ext hp.ext) h3
    cases h4
    exact ⟨hp.ext.trans hx2, hwf2⟩

/-! ## Piece 2: the frame's prefix has exactly `rP` entries, and every entry of both lists is live -/

section Frame

variable [I : IndCtx RState]

theorem iotaFrame_facts {cv : CValH} {mI rP : Nat} {σ σ' : RState}
    {pre doms : List Handle} {body : Handle}
    (hwf : (IndCtx.store σ).WF) (hlive : LiveE (IndCtx.store σ) cv.type)
    (h : (iotaFrame cv mI rP : AM RState (Option (List Handle × List Handle × Handle))) σ
      = .ok (some (pre, doms, body), σ')) :
    σ' = σ ∧ pre.length = rP ∧ (∀ t ∈ pre, LiveE (IndCtx.store σ) t) ∧
      doms.length = mI - rP + 1 ∧ ∀ d ∈ doms, LiveE (IndCtx.store σ) d := by
  simp only [iotaFrame] at h
  obtain ⟨o1, s1, h1, h2⟩ := am_bind_ok_inv h
  rw [stripPis_ok hwf rP cv.type hlive] at h1
  cases h1
  cases hq : stripP (IndCtx.store σ) 7 rP cv.type with
  | none => rw [hq] at h2; cases h2
  | some q =>
    obtain ⟨pre0, rest⟩ := q
    rw [hq] at h2
    obtain ⟨nw, s2, h3, h4⟩ := am_bind_ok_inv h2
    have hnw : nw = mI - rP + 1 ∧ s2 = σ := by
      unfold addWord at h3
      split at h3
      · cases h3
      · cases h3; exact ⟨rfl, rfl⟩
    obtain ⟨rfl, hs2⟩ := hnw
    subst s2
    obtain ⟨o2, s3, h5, h6⟩ := am_bind_ok_inv h4
    have hrest : ((IndCtx.store σ).viewE? rest).isSome = true := stripP_body_view hwf rP hlive hq
    rw [stripPis_ok hwf (mI - rP + 1) rest hrest] at h5
    cases h5
    cases hq2 : stripP (IndCtx.store σ) 7 (mI - rP + 1) rest with
    | none => rw [hq2] at h6; cases h6
    | some q2 =>
      obtain ⟨doms0, body0⟩ := q2
      rw [hq2] at h6
      cases h6
      obtain ⟨hlen1, hlive1⟩ := stripP_facts hwf 7 rP hq
      obtain ⟨hlen2, hlive2⟩ := stripP_facts hwf 7 (mI - rP + 1) hq2
      exact ⟨rfl, hlen1, hlive1, hlen2, hlive2⟩

end Frame

/-! ## Piece 3: the read past the motive's head, and the three facts -/

section Read

variable [I : IndCtx RState]

/-- **`iotaRecMajor`**: the answer's prefix is the frame's, every minor position is an index into it, and the
store only grew — the only step that writes is the `exprDropVars` over the major premise's parameters, and its
arguments are live because they are the arguments of a spine from the live index domain. -/
theorem iotaRecMajor_facts
    (hset : ∀ (s : RState) (st : Store), IndCtx.store (IndCtx.setStore s st) = st)
    (hbump : ∀ (s : RState), IndCtx.store (IndCtx.bumpGen s) = IndCtx.store s)
    {pre doms : List Handle} {nIdx rP k : Nat} {σ σ1 : RState} {rr : IotaRec}
    (hwf : (IndCtx.store σ).WF)
    (hdoms : ∀ d ∈ doms, LiveE (IndCtx.store σ) d) (hn : nIdx < doms.length)
    (h : (iotaRecMajorF2 pre doms nIdx rP k : AM RState (Option IotaRec)) σ = .ok (some rr, σ1)) :
    (IndCtx.store σ).Ext (IndCtx.store σ1) ∧ rr.pre = pre ∧ ∀ x ∈ rr.minors, x < pre.length := by
  simp only [iotaRecMajorF2] at h
  obtain ⟨minors, s1, h1, h2⟩ := am_bind_ok_inv h
  obtain ⟨e1, hmem⟩ := minorsFrom_inv pre.length (by omega) h1
  subst s1
  obtain ⟨dom, s2, h3, h4⟩ := am_bind_ok_inv h2
  have hdl : LiveE (IndCtx.store σ) doms[nIdx] := hdoms _ (List.getElem_mem hn)
  have e2 : dom = doms[nIdx] ∧ s2 = σ := by
    unfold exprGetDF2 at h3
    rw [List.getElem?_eq_getElem hn] at h3
    cases h3
    exact ⟨rfl, rfl⟩
  obtain ⟨rfl, hs2⟩ := e2
  subst s2
  obtain ⟨dh, s3, h5, h6⟩ := am_bind_ok_inv h4
  have e3 := getAppFn_state _ _ h5
  subst s3
  obtain ⟨g, s4, h7, h8⟩ := am_bind_ok_inv h6
  obtain ⟨e4, -⟩ := tagOf_inv h7
  subst s4
  split at h8
  · obtain ⟨o, s5, h9, h10⟩ := am_bind_ok_inv h8
    have e5 := viewConst_inv h9
    subst s5
    split at h10
    · cases h10
    · obtain ⟨args, s6, h11, h12⟩ := am_bind_ok_inv h10
      have e6 := getAppArgs_state _ _ h11
      subst s6
      obtain ⟨ps, s7, h13, h14⟩ := am_bind_ok_inv h12
      cases h14
      have hlt : doms[nIdx] < 3 * coreWalkFuel :=
        ConLecheX86.Prove.F11.WalkPureAux.lt_fuel (ConLecheX86.Prove.F7.LiveE.lt32 hwf hdl)
      have e : (getAppArgs coreWalkFuel doms[nIdx] : AM RState (List Handle)) σ
          = .ok (appArgsP (IndCtx.store σ) doms[nIdx], σ) :=
        getAppArgs_run hwf coreWalkFuel doms[nIdx] hdl hlt
      rw [e] at h11
      cases h11
      obtain ⟨hx, -⟩ := dropVarsList_ext hset hbump nIdx _ hwf
        (fun a ha => appArgsP_live hwf _ hdl a (List.mem_of_mem_take ha)) h13
      exact ⟨hx, rfl, fun x hx' => (hmem x hx').2⟩
  · cases h8

/-- **The three facts of `iotaRecOf`'s answer**, at a context with M4b's store accessors (`hstore`, `hset`):
every minor position is an index into the answer's prefix and at most `rP`, and every handle of the prefix is
live in the state the read ends in. -/
theorem iotaRecOf_facts' (hstore : ∀ s : RState, IndCtx.store s = s.store)
    (hset : ∀ (s : RState) (st : Store), IndCtx.store (IndCtx.setStore s st) = st)
    (hbump : ∀ (s : RState), IndCtx.store (IndCtx.bumpGen s) = IndCtx.store s)
    {cv : CValH} {mI rP : Nat} {σ σ1 : RState} {rr : IotaRec}
    (hwf : σ.store.WF) (hlive : LiveE σ.store cv.type)
    (h : (iotaRecOfF2 cv mI rP : AM RState (Option IotaRec)) σ = .ok (some rr, σ1)) :
    (∀ q ∈ rr.minors, q < rr.pre.length ∧ q ≤ rP) ∧ (∀ d ∈ rr.pre, LiveE σ1.store d) := by
  have hwf' : (IndCtx.store σ).WF := by rw [hstore]; exact hwf
  have hlive' : LiveE (IndCtx.store σ) cv.type := by rw [hstore]; exact hlive
  simp only [iotaRecOfF2] at h
  obtain ⟨o, s1, h1, h2⟩ := am_bind_ok_inv h
  cases o with
  | none => cases h2
  | some fr =>
    obtain ⟨pre, dr⟩ := fr
    obtain ⟨doms, body⟩ := dr
    obtain ⟨e1, hlen, hprel, hdlen, hdoml⟩ := iotaFrame_facts hwf' hlive' h1
    subst s1
    obtain ⟨hd, s2, h3, h4⟩ := am_bind_ok_inv h2
    have e2 := getAppFn_state _ _ h3
    subst s2
    obtain ⟨g, s3, h5, h6⟩ := am_bind_ok_inv h4
    obtain ⟨e3, -⟩ := tagOf_inv h5
    subst s3
    split at h6
    · obtain ⟨o2, s4, h7, h8⟩ := am_bind_ok_inv h6
      have e4 := viewBVar_inv h7
      subst s4
      split at h8
      · cases h8
      · obtain ⟨hx, hrp, hmin⟩ := iotaRecMajor_facts hset hbump hwf' hdoml (by omega) h8
        have hx' : σ.store.Ext σ1.store := by rw [hstore, hstore] at hx; exact hx
        refine ⟨fun q hq => ?_, fun d hd' => ?_⟩
        · rw [hrp]
          exact ⟨hmin q hq, by have := hmin q hq; omega⟩
        · rw [hrp] at hd'
          have hdd := hprel d hd'
          rw [hstore] at hdd
          exact hdd.ext hx'
    · cases h6

end Read

end ConLecheX86.F2.Prove.F11.Iota.RecOfMinors
