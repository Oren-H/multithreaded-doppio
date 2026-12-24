import ConLecheX86.F2.Prove.F7.CtxCall1
import ConLecheX86.M3c.Defeq
import ConLecheX86.M3b.Runs
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Link2

open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link

namespace ConLecheX86.F2.Prove.F7.RecEtaTele

variable {e : Bool} {k : KnotH} {fe : EnvV}

theorem m_zero_none {d f T : Nat} {σ σ1 : RState} (h1 : iotaRecAtHF2 fe e k d f σ = .ok (none, σ1)) :
    recEtaTeleHF2 e k fe 0 d f T σ = .ok (none, σ1) := by
  rw [recEtaTeleHF2]
  rm_simp [h1]

theorem m_zero_some {d f T a te : Nat} {bb : Bool} {σ σ1 σ2 σ3 : RState}
    (h1 : iotaRecAtHF2 fe e k d f σ = .ok (some a, σ1)) (h2 : k.infer d a σ1 = .ok (te, σ2))
    (h3 : k.defeq d te T σ2 = .ok (bb, σ3)) :
    recEtaTeleHF2 e k fe 0 d f T σ = .ok ((if bb then some a else none), σ3) := by
  rw [recEtaTeleHF2]
  cases bb <;> rm_simp [h1, h2, h3]

theorem m_succ_other {n d f T w : Nat} {v : NodeE} {σ σ1 : RState} (h1 : k.whnf d T σ = .ok (w, σ1))
    (hv : σ1.store.viewE? w = some v) (hne : ∀ a b, v ≠ .forallE a b) :
    recEtaTeleHF2 e k fe (n + 1) d f T σ = .ok (none, σ1) := by
  rw [recEtaTeleHF2]
  cases v with
  | forallE a b => exact absurd rfl (hne a b)
  | _ => rm_simp [h1, viewE, hv]

theorem m_succ_none {n d f T w dom body fv b' f' : Nat} {σ σ1 σ2 σ3 σ4 σ5 : RState}
    (h1 : k.whnf d T σ = .ok (w, σ1)) (hv : σ1.store.viewE? w = some (.forallE dom body))
    (h2 : ∀ {α : Type} (g : Handle → RM α), withOpenF2 d dom g true σ1 = under σ1.store.ctx (g fv) σ2) (h3 : Red.inst1F2 body fv 0 σ2 = .ok (b', σ3))
    (h4 : mkAppHF2 f fv σ3 = .ok (f', σ4)) (h5 : recEtaTeleHF2 e k fe n (d + 1) f' b' σ4 = .ok (none, σ5)) :
    recEtaTeleHF2 e k fe (n + 1) d f T σ = .ok (none, putCtx σ5 σ1.store.ctx) := by
  rw [recEtaTeleHF2]
  rm_simp [h1, viewE, hv]
  refine (h2 _).trans (under_ok ?_)
  rm_simp [h3, h4, h5]

theorem m_succ_some {n d f T w dom body fv b' f' a eA lam : Nat} {σ σ1 σ2 σ3 σ4 σ5 σ6 σ7 : RState}
    (h1 : k.whnf d T σ = .ok (w, σ1)) (hv : σ1.store.viewE? w = some (.forallE dom body))
    (h2 : ∀ {α : Type} (g : Handle → RM α), withOpenF2 d dom g true σ1 = under σ1.store.ctx (g fv) σ2) (h3 : Red.inst1F2 body fv 0 σ2 = .ok (b', σ3))
    (h4 : mkAppHF2 f fv σ3 = .ok (f', σ4)) (h5 : recEtaTeleHF2 e k fe n (d + 1) f' b' σ4 = .ok (some a, σ5))
    (h6 : clF2 d [fv] a σ5 = .ok (eA, σ6)) (h7 : mkLamHF2 dom eA σ6 = .ok (lam, σ7)) :
    recEtaTeleHF2 e k fe (n + 1) d f T σ = .ok (some lam, putCtx σ7 σ1.store.ctx) := by
  have h6' : closeHF2 d [fv] a 0 σ5 = .ok (eA, σ6) := h6
  rw [recEtaTeleHF2]
  rm_simp [h1, viewE, hv]
  refine (h2 _).trans (under_ok ?_)
  rm_simp [h3, h4, h5, h6', h7]

end ConLecheX86.F2.Prove.F7.RecEtaTele
