import ConLecheX86.F2.Prove.F11.Nest.ContainerCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Code.IbNestContainer
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Nest.Ctn
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Ctn

open_if_ns ConLecheX86.F2.Prove.F11

theorem strip_viewE_of_decodeE {st : Store} {c : Handle} (hd : (st.decodeE c).isSome) : (st.viewE? c).isSome := by
  rw [Store.decodeE.eq_def] at hd
  cases hc : st.viewE? c with
  | none => rw [hc] at hd; simp at hd
  | some _ => rfl

/-- The body of a live `∀` node of a well-formed store is live. -/
theorem forallE_body_live {st : Store} (hwf : st.WF) {h t b : Handle} (hv : st.viewE? h = some (.forallE t b)) :
    LiveE st b := by
  have hd := Link.decodeE_isSome_of_view hwf hv
  rw [Link.decodeE_of_view hwf hv] at hd
  have hb : (st.decodeE b).isSome := by
    cases h1 : st.decodeE t <;> cases h2 : st.decodeE b <;> simp_all [opt2]
  exact strip_viewE_of_decodeE hb

/-- **The body of a strip is live**: if `stripPis k e` answers `some (tys, rest)` (at the tier's instance `T.I`) and
`e` is a live expression node of a well-formed store, then `rest` is one. -/
theorem cl_strip_live' (T : TierI) {σ0 σ' : RState} (hwf : σ0.store.WF) (k : Nat) {e : Handle}
    {tys : List Handle} {rest : Handle} (he : LiveE σ0.store e)
    (h : @stripPis RState T.I k e σ0 = .ok (some (tys, rest), σ')) : LiveE σ0.store rest := by
  induction k generalizing e tys rest σ' with
  | zero =>
    rw [@stripPis.eq_1 RState T.I] at h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨⟨-, rfl⟩, -⟩ := h
    exact he
  | succ k ih =>
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp he
    rw [@stripPis.eq_2 RState T.I] at h
    cases v
    case forallE ty b =>
      have hb := forallE_body_live hwf hv
      simp only [Ind.tagOf, viewBind, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe, MonadStateOf.get,
        StateT.get, pure, StateT.pure, Except.pure, Except.bind, beq_self_eq_true, ↓reduceIte] at h
      cases hr : @stripPis RState T.I k b σ0 with
      | error x => rw [hr] at h; simp at h
      | ok r =>
        obtain ⟨o, σ2⟩ := r
        rw [hr] at h
        cases o with
        | none => simp [StateT.pure, pure, Except.pure] at h
        | some p =>
          obtain ⟨p1, p2⟩ := p
          simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
          obtain ⟨⟨-, rfl⟩, -⟩ := h
          exact ih hb hr
    all_goals
      simp [Ind.tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe, MonadStateOf.get,
        StateT.get, pure, StateT.pure, Except.pure, Except.bind] at h

end ConLecheX86.F2.Prove.F11.Nest.Ctn
