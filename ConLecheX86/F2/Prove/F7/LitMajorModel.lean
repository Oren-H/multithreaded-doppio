import ConLecheX86.F2.Prove.Kept.PutWhnf
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.Prove.F7.ProjLit

namespace ConLecheX86.F2.Prove.F7.LitMajorModel

open ConLecheX86.Model
open ConLecheX86.Model.M3c (mkAppHF2 mkNatLitHMkF2)
open ConLeche (natZeroName natSuccName)
open ConLecheX86.Prove.F7.ProjLit (view_run)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

variable {fe : EnvV} {eg : Bool} {σ : RState} {e : Handle}

/-- The number is kept: more than one word, and `Nat.succ` does not refuse its size. -/
def KeepsLong (n : Nat) (σ : RState) : Prop := 2 ^ 64 ≤ n ∧ ConLeche.Cached.natSizeBytes n ≤ σ.maxNatSize

theorem keep_no {n : Nat} {c : Handle} (h : ¬ KeepsLong n σ) : keepLongH fe eg n c e σ = .ok ((), σ) := by
  unfold keepLongH
  rw [RM.bind_ok (show (get : RM RState) σ = .ok (σ, σ) from rfl), ite_eq_right (show ¬ (2 ^ 64 ≤ n ∧ ConLeche.Cached.natSizeBytes n ≤ σ.maxNatSize) from h)]
  rfl

theorem keep_yes {L : Lim2} {n : Nat} {c : Handle} (h : KeepsLong n σ) : keepLongH fe eg n c e σ = putUMF2 L fe eg .whnf c e σ := by
  unfold keepLongH
  rw [RM.bind_ok (show (get : RM RState) σ = .ok (σ, σ) from rfl), ite_eq_left (show 2 ^ 64 ≤ n ∧ ConLeche.Cached.natSizeBytes n ≤ σ.maxNatSize from h), Kept.putWhnfM_eq L]

/-- No `Nat` literal: the answer is `e`. -/
theorem m_other {v : NodeE} (hv : σ.store.viewE? e = some v) (hn : ∀ m, v ≠ .natLit m) : litToCtorIfNatHF2 fe eg e σ = .ok (e, σ) := by
  unfold litToCtorIfNatHF2
  rw [RM.bind_ok (view_run hv)]
  cases v <;> first | exact absurd rfl (hn _) | rfl

/-- The run behind the view of a literal. -/
theorem run_lit {m : Nat} (hv : σ.store.viewE? e = some (.natLit m)) : litToCtorIfNatHF2 fe eg e σ =
    (Red.natLitHF2 fe >>= fun b => if b = true then (do let c ← Red.natLitToCtorMkF2 m; keepLongH fe eg m c e; pure c) else pure e : RM Handle) σ := by
  unfold litToCtorIfNatHF2
  rw [RM.bind_ok (view_run hv)]

/-- A `Nat` literal, `Nat` literals not expandable: `e`. -/
theorem m_keep {σ₁ : RState} {m : Nat} (hv : σ.store.viewE? e = some (.natLit m)) (hb : Red.natLitHF2 fe σ = .ok (false, σ₁)) :
    litToCtorIfNatHF2 fe eg e σ = .ok (e, σ₁) := by
  rw [run_lit hv, RM.bind_ok hb]
  rfl

/-- The literal `0`: `const Nat.zero []`. -/
theorem m_zero {σ₁ σ₂ : RState} {h : Handle} (hv : σ.store.viewE? e = some (.natLit 0)) (hb : Red.natLitHF2 fe σ = .ok (true, σ₁))
    (hz : Red.const0F2 natZeroName σ₁ = .ok (h, σ₂)) : litToCtorIfNatHF2 fe eg e σ = .ok (h, σ₂) := by
  rw [run_lit hv, RM.bind_ok hb]
  show (Red.natLitToCtorMkF2 0 >>= fun c => keepLongH fe eg 0 c e >>= fun _ => pure c : RM Handle) σ₁ = _
  rw [RM.bind_ok (show Red.natLitToCtorMkF2 0 σ₁ = .ok (h, σ₂) from hz), RM.bind_ok (keep_no fun hk => absurd hk.1 (by decide))]
  rfl

/-- The constructor form of `j + 1`: `app (const Nat.succ []) (lit j)`, in the model's intern order. -/
theorem succ_run {σ₁ σ₁' σ₂ σ₃ : RState} {hS l r : Handle} {j : Nat} (hs : Red.const0F2 natSuccName σ₁ = .ok (hS, σ₁'))
    (hl : mkNatLitHMkF2 j σ₁' = .ok (l, σ₂)) (ha : mkAppHF2 hS l σ₂ = .ok (r, σ₃)) : Red.natLitToCtorMkF2 (j + 1) σ₁ = .ok (r, σ₃) := by
  show (Red.const0F2 natSuccName >>= fun s => Red.mkEMkF2 (.natLit j) >>= fun l => Red.mkAppF2 s l) σ₁ = _
  rw [RM.bind_ok hs, RM.bind_ok (show Red.mkEMkF2 (.natLit j) σ₁' = .ok (l, σ₂) from hl)]
  exact ha

/-- The literal `j + 1` of which nothing is kept. -/
theorem m_succ {σ₁ σ₁' σ₂ σ₃ : RState} {hS l r : Handle} {j : Nat} (hv : σ.store.viewE? e = some (.natLit (j + 1))) (hb : Red.natLitHF2 fe σ = .ok (true, σ₁))
    (hs : Red.const0F2 natSuccName σ₁ = .ok (hS, σ₁')) (hl : mkNatLitHMkF2 j σ₁' = .ok (l, σ₂)) (ha : mkAppHF2 hS l σ₂ = .ok (r, σ₃)) (hk : ¬ KeepsLong (j + 1) σ₃) :
    litToCtorIfNatHF2 fe eg e σ = .ok (r, σ₃) := by
  rw [run_lit hv, RM.bind_ok hb]
  show (Red.natLitToCtorMkF2 (j + 1) >>= fun c => keepLongH fe eg (j + 1) c e >>= fun _ => pure c : RM Handle) σ₁ = _
  rw [RM.bind_ok (succ_run hs hl ha), RM.bind_ok (keep_no hk)]
  rfl

/-- **A long number `j + 1`**: its literal `e` is kept at `succ j`. -/
theorem m_long {L : Lim2} {σ₁ σ₁' σ₂ σ₃ σ₄ : RState} {hS l r : Handle} {j : Nat} (hv : σ.store.viewE? e = some (.natLit (j + 1)))
    (hb : Red.natLitHF2 fe σ = .ok (true, σ₁)) (hs : Red.const0F2 natSuccName σ₁ = .ok (hS, σ₁')) (hl : mkNatLitHMkF2 j σ₁' = .ok (l, σ₂))
    (ha : mkAppHF2 hS l σ₂ = .ok (r, σ₃)) (hk : KeepsLong (j + 1) σ₃) (hp : putUMF2 L fe eg .whnf r e σ₃ = .ok ((), σ₄)) :
    litToCtorIfNatHF2 fe eg e σ = .ok (r, σ₄) := by
  rw [run_lit hv, RM.bind_ok hb]
  show (Red.natLitToCtorMkF2 (j + 1) >>= fun c => keepLongH fe eg (j + 1) c e >>= fun _ => pure c : RM Handle) σ₁ = _
  rw [RM.bind_ok (succ_run hs hl ha), RM.bind_ok ((keep_yes (L := L) hk).trans hp)]
  rfl

end ConLecheX86.F2.Prove.F7.LitMajorModel
