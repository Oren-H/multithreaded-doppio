import ConLecheX86.Prove.F11.InstPisWithModel
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.M4b.Positivity
import ConLecheX86.M3a.RedBase
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.InstPis
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.InstPis

open_if_ns ConLecheX86.F2.Prove.F11

/-! ## The model at the tier's context, one argument at a time -/

variable (T : TierI)

theorem tier_runStoreW {α : Type} (f : Store → Option (α × Store)) :
    @runStoreW RState T.I α f = Red.runW f := by
  funext s
  simp only [runStoreW, getStore, setStore, Red.runW, T.store_eq, T.setStore_eq, fail, CheckError.exit]
  cases h : f s.store <;> simp [*, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
    StateT.pure, Except.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, set, StateT.set, Except.bind] <;> rfl

/-- **M4b's `instantiate1Fast` at `T.I` is M3a's `inst1W` run on the store: `Red.inst1`**. -/
theorem tier_inst1 (fuel : Nat) (e v : Handle) (d : Nat) :
    @instantiate1FastF2 RState T.I fuel e v d = Red.inst1F2 e v d :=
  tier_runStoreW T _

theorem tier_tagOf {σ : RState} {h : Handle} {v : NodeE} (hv : σ.store.viewE? h = some v) :
    @tagOf RState T.I h σ = .ok (tagE v, σ) := by
  simp only [tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.bind, Except.pure]
  cases v <;> rfl

theorem tier_viewBind_pi {σ : RState} {h d b : Handle} (hv : σ.store.viewE? h = some (.forallE d b)) :
    @viewBind RState T.I h σ = .ok (some (d, b), σ) := by
  simp only [viewBind, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.bind, Except.pure]

/-- A `Π` and the argument `a`: the model goes on with the instantiated body. -/
theorem ipw_step {σ σ' : RState} {a : Handle} {args : List Handle} {t d b r : Handle}
    (hv : σ.store.viewE? t = some (.forallE d b)) (hi : Red.inst1F2 b a 0 σ = .ok (r, σ')) :
    @instPisWithF2 RState T.I (a :: args) t σ = @instPisWithF2 RState T.I args r σ' := by
  rw [@instPisWithF2.eq_2 RState T.I]
  rw [RM.bind_ok (tier_tagOf T hv)]
  have hb : (tagE (NodeE.forallE d b) == ETag.forallE) = true := rfl
  simp only [hb, ↓reduceIte]
  rw [RM.bind_ok (tier_viewBind_pi T hv)]
  show (do let b ← @instantiate1FastF2 RState T.I coreWalkFuel b a 0; @instPisWithF2 RState T.I args b) σ = _
  rw [tier_inst1, RM.bind_ok hi]

/-- No `Π` (and an argument left): the model answers `none`. -/
theorem ipw_none {σ : RState} {a : Handle} {args : List Handle} {t : Handle} {v : NodeE}
    (hv : σ.store.viewE? t = some v) (hn : tagE v ≠ ETag.forallE) :
    @instPisWithF2 RState T.I (a :: args) t σ = .ok (none, σ) := by
  rw [@instPisWithF2.eq_2 RState T.I]
  rw [RM.bind_ok (tier_tagOf T hv)]
  have hb : (tagE v == ETag.forallE) = false := by simpa using hn
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- What the loop has done after `i` arguments, at the term `t` and the state `σi`: every answer of the model on
the rest is the whole model's answer from the entry state. -/
def Done (as : List Handle) (e : Handle) (σ0 : RState) (i : Nat) (t : Handle) (σi : RState) : Prop :=
  ∀ v σ', @instPisWithF2 RState T.I (as.drop i) t σi = .ok (v, σ') → @instPisWithF2 RState T.I as e σ0 = .ok (v, σ')

theorem Done.zero (as : List Handle) (e : Handle) (σ0 : RState) : Done T as e σ0 0 e σ0 := by
  intro v σ' h; simpa using h

theorem Done.step {as : List Handle} {e : Handle} {σ0 σi σj : RState} {i : Nat} {t d b r : Handle}
    (hi : i < as.length) (hd : Done T as e σ0 i t σi) (hv : σi.store.viewE? t = some (.forallE d b))
    (hc : Red.inst1F2 b (as[i]) 0 σi = .ok (r, σj)) : Done T as e σ0 (i + 1) r σj := by
  intro v σ' h
  apply hd
  rw [List.drop_eq_getElem_cons hi, ipw_step T hv hc]
  exact h

theorem Done.last {as : List Handle} {e : Handle} {σ0 σn : RState} {t : Handle}
    (hd : Done T as e σ0 as.length t σn) : @instPisWithF2 RState T.I as e σ0 = .ok (some t, σn) := by
  apply hd
  rw [List.drop_length]; rfl

theorem Done.none {as : List Handle} {e : Handle} {σ0 σi : RState} {i : Nat} {t : Handle} {v : NodeE}
    (hi : i < as.length) (hd : Done T as e σ0 i t σi) (hv : σi.store.viewE? t = some v)
    (hn : tagE v ≠ ETag.forallE) : @instPisWithF2 RState T.I as e σ0 = .ok (none, σi) := by
  apply hd
  rw [List.drop_eq_getElem_cons hi, ipw_none T hv hn]

end ConLecheX86.F2.Prove.F11.InstPis
