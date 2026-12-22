import ConLecheX86.M3c.Defeq
import ConLecheX86.M3b.Runs
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link

namespace ConLecheX86.F2.Prove.F7.StructEtaCert
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

variable {e : Bool} {k : KnotH} {fe : EnvV}

/-- `ioNeutralH b` from the head `h` of `b`'s spine. -/
def ioNeutralOf : NodeE → Bool
  | .lam .. | .letE .. | .bvar _ => false
  | _ => true

theorem m_ioNeutral {b h : Nat} {v : NodeE} {σ : RState} (hfn : Red.appFnS σ.store b = some h)
    (hv : σ.store.viewE? h = some v) : ioNeutralH b σ = .ok (ioNeutralOf v, σ) := by
  unfold ioNeutralH headViewH Red.appFn Red.readS
  cases v <;> rm_simp [hfn, viewE, hv, ioNeutralOf]

/-- The head is not a constant: neither reader holds. -/
theorem m_notconst {d a b h : Nat} {v : NodeE} {σ : RState} (hfn : Red.appFnS σ.store a = some h)
    (hv : σ.store.viewE? h = some v) (hnc : ∀ c us, v ≠ .const c us) :
    structEtaCertHF2 e k fe d a b σ = .ok (false, σ) := by
  unfold structEtaCertHF2 etaCtorShapeH etaCtorPartialH headViewH Red.appFn Red.readS
  cases v with
  | const c us => exact absurd rfl (hnc c us)
  | _ => rm_simp [hfn, viewE, hv]

/-- The head is a constant whose record is not a constructor: neither reader holds. -/
theorem m_notctor {d a b h c us : Nat} {σ : RState} (hfn : Red.appFnS σ.store a = some h)
    (hv : σ.store.viewE? h = some (.const c us))
    (hnf : ∀ cv np nf T, fe.findV σ.store c ≠ some (.ctorInfo cv np nf T)) :
    structEtaCertHF2 e k fe d a b σ = .ok (false, σ) := by
  unfold structEtaCertHF2 etaCtorShapeH etaCtorPartialH headViewH Red.appFn Red.readS
  cases hf : fe.findV σ.store c with
  | none => rm_simp [hfn, viewE, hv, findC, hf]
  | some ciF2 =>
    cases ciF2 with
    | ctorInfo cv np nf T => exact absurd hf (hnf cv np nf T)
    | _ => rm_simp [hfn, viewE, hv, findC, hf]

/-- The shape holds (`na = np + nf`): the full certificate. -/
theorem m_full {d a b h c us na np nf T : Nat} {cv : CValH} {σ : RState} (hfn : Red.appFnS σ.store a = some h)
    (hv : σ.store.viewE? h = some (.const c us)) (hf : fe.findV σ.store c = some (.ctorInfo cv np nf T))
    (hn : Red.numArgsS σ.store a 0 = some na) (heq : na = np + nf) :
    structEtaCertHF2 e k fe d a b σ = structEtaFullHF2 e k fe d a b σ := by
  unfold structEtaCertHF2 etaCtorShapeH headViewH Red.appFn Red.numArgs Red.readS
  rm_simp [hfn, viewE, hv, findC, hf, hn, heq]

/-- More arguments than the constructor takes: neither reader holds. -/
theorem m_gt {d a b h c us na np nf T : Nat} {cv : CValH} {σ : RState} (hfn : Red.appFnS σ.store a = some h)
    (hv : σ.store.viewE? h = some (.const c us)) (hf : fe.findV σ.store c = some (.ctorInfo cv np nf T))
    (hn : Red.numArgsS σ.store a 0 = some na) (hgt : np + nf < na) :
    structEtaCertHF2 e k fe d a b σ = .ok (false, σ) := by
  unfold structEtaCertHF2 etaCtorShapeH etaCtorPartialH headViewH Red.appFn Red.numArgs Red.readS
  have h1 : na ≠ np + nf := by omega
  have h2 : ¬ na < np + nf := by omega
  rm_simp [hfn, viewE, hv, findC, hf, hn, h1, h2]

/-- Fewer arguments, and the inductive has no table: the partial reader answers none. -/
theorem m_lt_notable {d a b h c us na np nf T : Nat} {cv : CValH} {σ : RState}
    (hfn : Red.appFnS σ.store a = some h)
    (hv : σ.store.viewE? h = some (.const c us)) (hf : fe.findV σ.store c = some (.ctorInfo cv np nf T))
    (hn : Red.numArgsS σ.store a 0 = some na) (hlt : na < np + nf) (ht : fe.findTableV σ.store T = none) :
    structEtaCertHF2 e k fe d a b σ = .ok (false, σ) := by
  unfold structEtaCertHF2 etaCtorShapeH etaCtorPartialH headViewH Red.appFn Red.numArgs Red.readS
  have h1 : na ≠ np + nf := by omega
  cases hT : fe.findV σ.store T with
  | none => rm_simp [hfn, viewE, hv, findC, hf, hn, h1, hlt, hT]
  | some ciF2 =>
    cases ciF2 <;> rm_simp [hfn, viewE, hv, findC, hf, hn, h1, hlt, hT, findTableC, ht]

theorem m_lt_gate {d a b h c us na np nf T : Nat} {cv cvT : CValH} {caps : IndCapsH} {tbl : ProjTableH}
    {σ : RState} (hfn : Red.appFnS σ.store a = some h)
    (hv : σ.store.viewE? h = some (.const c us)) (hf : fe.findV σ.store c = some (.ctorInfo cv np nf T))
    (hn : Red.numArgsS σ.store a 0 = some na) (hlt : na < np + nf)
    (hT : fe.findV σ.store T = some (.indInfo cvT caps)) (ht : fe.findTableV σ.store T = some tbl)
    (hg : ¬ (caps.eta = true ∧ tbl.ctor = c)) :
    structEtaCertHF2 e k fe d a b σ = .ok (false, σ) := by
  unfold structEtaCertHF2 etaCtorShapeH etaCtorPartialH headViewH Red.appFn Red.numArgs Red.readS
  have h1 : na ≠ np + nf := by omega
  rm_simp [hfn, viewE, hv, findC, hf, hn, h1, hlt, hT, findTableC, ht, hg]

/-- The tail of `structEtaCertH` after the partial reader answered `some m`. -/
noncomputable def tail (e : Bool) (k : KnotH) (fe : EnvV) (d a b m : Nat) : RM Bool := do
  if !(← ioNeutralH b) then pure false else do
  let ta ← k.inferIO d a
  let tb ← k.inferIO d b
  if ← k.defeq d tb ta then structEtaExpandHF2 e k fe m d a b ta
  else pure false

theorem m_lt_go {d a b h c us na np nf T : Nat} {cv cvT : CValH} {caps : IndCapsH} {tbl : ProjTableH}
    {σ : RState} (hfn : Red.appFnS σ.store a = some h)
    (hv : σ.store.viewE? h = some (.const c us)) (hf : fe.findV σ.store c = some (.ctorInfo cv np nf T))
    (hn : Red.numArgsS σ.store a 0 = some na) (hlt : na < np + nf)
    (hT : fe.findV σ.store T = some (.indInfo cvT caps)) (ht : fe.findTableV σ.store T = some tbl)
    (hg : caps.eta = true ∧ tbl.ctor = c) :
    structEtaCertHF2 e k fe d a b σ = tail e k fe d a b (np + nf - na) σ := by
  unfold structEtaCertHF2 etaCtorShapeH etaCtorPartialH headViewH Red.appFn Red.numArgs Red.readS tail
  have h1 : na ≠ np + nf := by omega
  rm_simp [hfn, viewE, hv, findC, hf, hn, h1, hlt, hT, findTableC, ht, hg]

/-! ## The tail's runs -/

theorem t_notneutral {d a b m : Nat} {σ : RState} (h : ioNeutralH b σ = .ok (false, σ)) :
    tail e k fe d a b m σ = .ok (false, σ) := by
  unfold tail; rm_simp [h]

theorem t_defeq_false {d a b m ta tb : Nat} {σ σ1 σ2 σ3 : RState} (h0 : ioNeutralH b σ = .ok (true, σ))
    (h1 : k.inferIO d a σ = .ok (ta, σ1)) (h2 : k.inferIO d b σ1 = .ok (tb, σ2))
    (h3 : k.defeq d tb ta σ2 = .ok (false, σ3)) :
    tail e k fe d a b m σ = .ok (false, σ3) := by
  unfold tail; rm_simp [h0, h1, h2, h3]

theorem t_expand {d a b m ta tb : Nat} {σ σ1 σ2 σ3 : RState} (h0 : ioNeutralH b σ = .ok (true, σ))
    (h1 : k.inferIO d a σ = .ok (ta, σ1)) (h2 : k.inferIO d b σ1 = .ok (tb, σ2))
    (h3 : k.defeq d tb ta σ2 = .ok (true, σ3)) :
    tail e k fe d a b m σ = structEtaExpandHF2 e k fe m d a b ta σ3 := by
  unfold tail; rm_simp [h0, h1, h2, h3]

end ConLecheX86.F2.Prove.F7.StructEtaCert
