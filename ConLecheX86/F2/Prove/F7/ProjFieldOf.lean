import ConLecheX86.F2.Prove.F7.ProjFieldDef
import ConLecheX86.F2.Prove.F7.ProjFieldCode
import ConLecheX86.F2.Prove.F7.PairMeets2
import ConLecheX86.F2.Prove.F7.ReduceNatBase
import ConLecheX86.F2.Prove.Env.FindLemmas
import ConLecheX86.Hand.Prove.F7.DefeqLazyCuts
import ConLecheX86.Hand.Prove.F7.ProjLazyLemmas
import ConLecheX86.Prove.F7.UnfoldDefBase
import ConLecheX86.Prove.F7.WcR3Aux

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC

namespace ConLecheX86.F2.Prove.F7.ProjFieldOf
open_if_ns ConLecheX86.Prove

open ConLecheX86.F2.Prove.F7.DefeqLazy (kc_split peel8)

/-! ## The model's four ends -/

section Model

variable {k : KnotH} {fe : EnvV} {d f sn i h c us : Nat} {σ : RState}

theorem run_appFn (hh : Red.appFnS σ.store f = some h) : Red.appFn f σ = .ok (h, σ) := by
  simp [Red.appFn, Red.readS, hh, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind]

theorem run_view {v : NodeE} (hv : σ.store.viewE? h = some v) : viewE h σ = .ok (v, σ) := by
  simp [viewE, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind]

theorem run_findC : findC fe c σ = .ok (fe.findV σ.store c, σ) := by
  simp [findC, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind]

/-- The head is no constant. -/
theorem of_other {v : NodeE} (hh : Red.appFnS σ.store f = some h) (hv : σ.store.viewE? h = some v) (hne : tagOf (.e v) ≠ 4) :
    projFieldOfHF2 k fe d f sn i σ = .ok (none, σ) := by
  unfold projFieldOfHF2
  rw [RM.bind_ok (run_appFn hh), RM.bind_ok (run_view hv)]
  cases v with
  | const c us => exact absurd rfl hne
  | _ => rfl

/-- The head's name has no declaration number. -/
theorem of_w0 (hh : Red.appFnS σ.store f = some h) (hv : σ.store.viewE? h = some (.const c us)) (h0 : σ.store.declOf c = 0) :
    projFieldOfHF2 k fe d f sn i σ = .ok (none, σ) := by
  unfold projFieldOfHF2
  rw [RM.bind_ok (run_appFn hh), RM.bind_ok (run_view hv)]
  dsimp only
  rw [RM.bind_ok (m := get) (v := σ) (σ₁ := σ) rfl, ite_eq_left h0]
  rfl

/-- The head's constant is no definition. -/
theorem of_nodef (hh : Red.appFnS σ.store f = some h) (hv : σ.store.viewE? h = some (.const c us)) (h0 : σ.store.declOf c ≠ 0)
    (hf : ∀ cv a b, fe.findV σ.store c ≠ some (.defnInfo cv a b)) : projFieldOfHF2 k fe d f sn i σ = .ok (none, σ) := by
  unfold projFieldOfHF2
  rw [RM.bind_ok (run_appFn hh), RM.bind_ok (run_view hv)]
  dsimp only
  rw [RM.bind_ok (m := get) (v := σ) (σ₁ := σ) rfl, ite_eq_right h0, RM.bind_ok run_findC]
  cases hc : fe.findV σ.store c with
  | none => rfl
  | some ci =>
    cases ci with
    | defnInfo cv a b => exact absurd hc (hf cv a b)
    | _ => rfl

/-- The projection's node is made and asked. -/
theorem of_field {cv : CValH} {a p w : Handle} {b : ConLeche.ReducibilityHint} {σ1 σ2 : RState} (hh : Red.appFnS σ.store f = some h)
    (hv : σ.store.viewE? h = some (.const c us)) (h0 : σ.store.declOf c ≠ 0) (hf : fe.findV σ.store c = some (.defnInfo cv a b))
    (hm : mkProjHF2 sn i f σ = .ok (p, σ1)) (hw : k.whnfCore false d p σ1 = .ok (w, σ2)) :
    projFieldOfHF2 k fe d f sn i σ = .ok (some (if w = p then none else some w), σ2) := by
  unfold projFieldOfHF2
  rw [RM.bind_ok (run_appFn hh), RM.bind_ok (run_view hv)]
  dsimp only
  rw [RM.bind_ok (m := get) (v := σ) (σ₁ := σ) rfl, ite_eq_right h0, RM.bind_ok run_findC, hf]
  dsimp only
  rw [RM.bind_ok hm, RM.bind_ok hw]
  rfl

end Model

/-! ## The cut table -/

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-! ## The frame -/

/-! ## The regions -/

section Regions

end Regions

end ConLecheX86.F2.Prove.F7.ProjFieldOf
