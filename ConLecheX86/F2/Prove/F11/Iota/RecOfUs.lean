import ConLecheX86.F2.Prove.F11.Iota.RecOfMinors
import ConLecheX86.Prove.F11.DabsArms
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DreadRead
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
import ConLecheX86.F2.Prove.F11.TierBridge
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
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.RecOfUs
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Iota
open ConLecheX86.F2.Prove.F11.Iota.RecOfMinors (viewBVar_inv viewConst_inv minorsFrom_inv iotaFrame_facts)
open ConLecheX86.F2.Prove.F11.StreamNested (am_bind_ok_inv tagOf_inv getAppFn_state)

set_option linter.unusedSectionVars false

/-- An accepting `viewConst` saw a `const` node. -/
theorem viewConst_some {σ : Type} [IndCtx σ] {h n us : Handle} {s s' : σ}
    (hr : (viewConst h : AM σ (Option (Handle × Handle))) s = .ok (some (n, us), s')) :
    (IndCtx.store s).viewE? h = some (.const n us) := by
  have e : (viewConst h : AM σ (Option (Handle × Handle))) s =
      (match (IndCtx.store s).viewE? h with
        | some (.const n us) => pure (some (n, us))
        | _ => pure none : AM σ (Option (Handle × Handle))) s := rfl
  rw [e] at hr
  cases hv : (IndCtx.store s).viewE? h with
  | none => rw [hv] at hr; cases hr
  | some v => rw [hv] at hr; cases v <;> (cases hr; try rfl)

section Read

variable [I : IndCtx RState]

/-- **`iotaRecMajor`'s levels handle is below `2 ^ 32`.** The read before `viewConst` leaves the state, so the
constant node is one of the well-formed store of the start. -/
theorem iotaRecMajor_us_lt
    {pre doms : List Handle} {nIdx rP k : Nat} {σ σ1 : RState} {rr : IotaRec}
    (hwf : (IndCtx.store σ).WF) (hn : nIdx < doms.length)
    (h : (iotaRecMajorF2 pre doms nIdx rP k : AM RState (Option IotaRec)) σ = .ok (some rr, σ1)) :
    rr.us < 2 ^ 32 := by
  simp only [iotaRecMajorF2] at h
  obtain ⟨minors, s1, h1, h2⟩ := am_bind_ok_inv h
  obtain ⟨e1, -⟩ := minorsFrom_inv pre.length (by omega) h1
  subst s1
  obtain ⟨dom, s2, h3, h4⟩ := am_bind_ok_inv h2
  have e2 : s2 = σ := by
    unfold exprGetDF2 at h3
    rw [List.getElem?_eq_getElem hn] at h3
    cases h3
    rfl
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
    cases o with
    | none => cases h10
    | some p =>
      obtain ⟨n, us⟩ := p
      obtain ⟨args, s6, h11, h12⟩ := am_bind_ok_inv h10
      obtain ⟨ps, s7, h13, h14⟩ := am_bind_ok_inv h12
      cases h14
      have hv := viewConst_some h9
      have hk := (ConLecheX86.Prove.F11.TargetAbs.const_kids_lt hwf hv).2
      have hl : LiveE (IndCtx.store σ) dh := by
        show ((IndCtx.store σ).viewE? dh).isSome = true
        rw [hv]; rfl
      have h32 := ConLecheX86.Prove.F7.LiveE.lt32 hwf hl
      exact Nat.lt_trans hk h32
  · cases h8

/-- **`iotaRecOf`'s levels handle is below `2 ^ 32`**, at a context with M4b's store accessor (`hstore`). -/
theorem iotaRecOf_us_lt' (hstore : ∀ s : RState, IndCtx.store s = s.store)
    {cv : CValH} {mI rP : Nat} {σ σ1 : RState} {rr : IotaRec}
    (hwf : σ.store.WF) (hlive : LiveE σ.store cv.type)
    (h : (iotaRecOfF2 cv mI rP : AM RState (Option IotaRec)) σ = .ok (some rr, σ1)) :
    rr.us < 2 ^ 32 := by
  have hwf' : (IndCtx.store σ).WF := by rw [hstore]; exact hwf
  have hlive' : LiveE (IndCtx.store σ) cv.type := by rw [hstore]; exact hlive
  simp only [iotaRecOfF2] at h
  obtain ⟨o, s1, h1, h2⟩ := am_bind_ok_inv h
  cases o with
  | none => cases h2
  | some fr =>
    obtain ⟨pre, dr⟩ := fr
    obtain ⟨doms, body⟩ := dr
    obtain ⟨e1, -, -, hdlen, -⟩ := iotaFrame_facts hwf' hlive' h1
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
      · exact iotaRecMajor_us_lt hwf' (by omega) h8
    · cases h6

end Read

end ConLecheX86.F2.Prove.F11.Iota.RecOfUs
