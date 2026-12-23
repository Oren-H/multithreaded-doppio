import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Leaf.WhnfTele
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Leaf

variable (T : TierI)

/-- `view h` at a live node: the node, the state unchanged. -/
theorem view_ok {σ : RState} {h : Handle} {v : NodeE} (hv : σ.store.viewE? h = some v) :
    (@view RState (T.I) h) σ = .ok (v, σ) := by
  show (match (T.I.store σ).viewE? h with
    | some v => pure v
    | none => fail (CheckError.internal "arena: dangling expression handle") : AM RState NodeE) σ = _
  rw [T.store_eq, hv]; rfl

/-- **A sort and no binder left**: the telescope's answer. -/
theorem tele_sort (mode : ConLeche.CheckMode) (fe : EnvV) (i : Nat) (e : Handle) (out : List Handle)
    {σ σ1 : RState} {e2 s : Handle}
    (hw : (T.K fe fuelTop false).whnf i e σ = .ok (e2, σ1)) (hv : σ1.store.viewE? e2 = some (.sort s)) :
    (@whnfTelescopeF2 RState (T.I) mode fe i 0 e out) σ = .ok ((out, s), σ1) := by
  rw [@whnfTelescopeF2.eq_1 RState (T.I)]
  have hw' : (@whnf RState (T.I) mode fe checkFuel i e) σ = .ok (e2, σ1) := by
    show (T.I.whnf fe i e) σ = _
    rw [T.whnf_eq]; exact hw
  rw [F7.RM.bind_ok hw', F7.RM.bind_ok (view_ok T hv)]
  rfl

theorem tele_pi (mode : ConLeche.CheckMode) (fe : EnvV) (i n : Nat) (e : Handle) (out : List Handle)
    {σ σ1 σ2 σ3 : RState} {e2 dom body fv b : Handle}
    (hw : (T.K fe fuelTop false).whnf i e σ = .ok (e2, σ1)) (hv : σ1.store.viewE? e2 = some (.forallE dom body))
    (hf : (@internFVarEF2 RState (T.I) i dom) σ1 = .ok (fv, σ2))
    (hb : (@instantiate1FastF2 RState (T.I) coreWalkFuel body fv 0) σ2 = .ok (b, σ3)) :
    (@whnfTelescopeF2 RState (T.I) mode fe i (n + 1) e out) σ =
      (@whnfTelescopeF2 RState (T.I) mode fe (i + 1) n b (out ++ [dom])) σ3 := by
  rw [@whnfTelescopeF2.eq_1 RState (T.I)]
  have hw' : (@whnf RState (T.I) mode fe checkFuel i e) σ = .ok (e2, σ1) := by
    show (T.I.whnf fe i e) σ = _
    rw [T.whnf_eq]; exact hw
  rw [F7.RM.bind_ok hw', F7.RM.bind_ok (view_ok T hv)]
  show (do
    let fv ← @internFVarEF2 RState (T.I) i dom
    let b ← @instantiate1FastF2 RState (T.I) coreWalkFuel body fv 0
    @whnfTelescopeF2 RState (T.I) mode fe (i + 1) n b (out ++ [dom]) : RM _) σ1 = _
  rw [F7.RM.bind_ok hf, F7.RM.bind_ok hb]

end ConLecheX86.F2.Prove.F11.Leaf.WhnfTele
