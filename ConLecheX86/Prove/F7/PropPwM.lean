import ConLecheX86.Prove.F7.G7aSpec
import ConLecheX86.Prove.F5.Spine

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F7.PropPw

/-! ## Runs of the readers -/

section Readers

variable {σ : RState}

theorem bind_run {α β : Type} {m : RM α} {f : α → RM β} {a : α} {σ' : RState} (h : m σ = .ok (a, σ')) :
    (m >>= f) σ = f a σ' := by
  show (do let p ← m σ; f p.1 p.2 : Except Stop (β × RState)) = _
  rw [h]; rfl

theorem viewE_run {w : Handle} {v : NodeE} (hv : σ.store.viewE? w = some v) : viewE w σ = .ok (v, σ) := by
  unfold viewE
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, Except.pure, Except.bind, hv,
    StateT.pure]

theorem readS_run {α : Type} {f : Store → Option α} {a : α} (h : f σ.store = some a) :
    Red.readS f σ = .ok (a, σ) := by
  unfold Red.readS
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, Except.pure, Except.bind, h,
    StateT.pure]

theorem appFn_run {h a : Handle} (hf : Red.appFnS σ.store h = some a) : Red.appFn h σ = .ok (a, σ) :=
  readS_run hf

end Readers

/-! ## The continuations, as the model writes them -/

/-! ## The walk (W) and the head (H) -/

section Walk

variable {fe : EnvV} {σ : RState}

end Walk

/-! ## The tail: `none` is code 0, `never` is code 1 -/

section Tail

variable {σ : RState}

end Tail

/-! ## The type's sort (T) and its head (`headTypePWLH`) -/

section TypeSort

variable {fe : EnvV} {σ : RState}

end TypeSort

/-! ## The peel (K), the unwrap (U), the residual (R) -/

section Peel

variable {fe : EnvV} {σ : RState}

theorem uw_nconst {e hd : Handle} {f : Nat} {v : NodeE} (ha : Red.appFnS σ.store e = some hd)
    (hv : σ.store.viewE? hd = some v) (hc : ∀ c us, v ≠ .const c us) :
    unwrapIdDefsH fe (f + 1) e σ = .ok (e, σ) := by
  rw [unwrapIdDefsH, bind_run (appFn_run ha), bind_run (viewE_run hv)]
  cases v with
  | const c us => exact absurd rfl (hc c us)
  | _ => rfl

theorem lp_lam {k h t b : Handle} (hv : σ.store.viewE? h = some (.lam t b)) (hb : b < h) :
    lamProjH? k h σ = lamProjH? (k + 1) b σ := by
  rw [lamProjH?, bind_run (viewE_run hv)]
  simp only [hb, ite_true]

end Peel

end ConLecheX86.Prove.F7.PropPw
