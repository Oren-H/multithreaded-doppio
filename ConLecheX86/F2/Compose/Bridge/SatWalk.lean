import ConLecheX86.Prove.F11.Tbl.CtModelAux
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.Prove.Store.BvarLimit
import ConLecheX86.F2.Prove.Store.BvarLimit
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Compose.Bridge.SatWalk
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

theorem bvarB_sat_ok (T : TierI) :
    ∀ {σ : RState} {img : StoreImg2} {tv : T.V.T.Img}, T.V.T.ok σ.store img tv → σ.store.WF2 →
      ∀ {h : Handle} {E : ConLeche.Expr}, σ.store.decodeE h = some E → σ.store.lbr h = satLbr →
        @bvarB RState T.I coreWalkFuel h σ = .ok (E.bvarBound, σ) := by
  intro σ _img _tv _hok hwf2 h E hd hsat
  have hwf : σ.store.WF := hwf2.toWF
  have hst : T.I.store σ = σ.store := T.store_eq σ
  have hwf' : (T.I.store σ).WF := by rw [hst]; exact hwf
  have hd' : (T.I.store σ).decodeE h = some E := by rw [hst]; exact hd
  have hl : ConLecheX86.Prove.F7.LiveE (T.I.store σ) h := by
    rw [hst]; exact ConLecheX86.Prove.F11.WalkPureAux.viewE_isSome_of_decodeE (by rw [hd]; rfl)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  have hsat' : (T.I.store σ).lbr h = satLbr := by rw [hst]; exact hsat
  obtain ⟨m', -, hw⟩ := @ConLecheX86.Prove.F11.Tbl.CtModelAux.walk_ok RState T.I σ hwf' coreWalkFuel ∅ h E
    (ConLecheX86.Link.Ind.MemoOK_si'.empty _ _) hd' (ConLecheX86.Prove.F11.WalkPureAux.lt_fuel (ConLecheX86.Prove.F7.LiveE.lt32 hwf' hl))
  simp only [StateT.run] at hw
  simp [bvarB, getStore, hv, hsat', hw, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.pure, Except.pure, Except.bind]

end ConLecheX86.F2.Compose.Bridge.SatWalk

/-! Axiom guards: every theorem of this file on the three standard axioms. -/
