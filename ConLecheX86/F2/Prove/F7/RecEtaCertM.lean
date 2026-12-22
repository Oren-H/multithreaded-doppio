import ConLecheX86.M3c.Defeq
import ConLecheX86.M3b.Runs
import ConLecheX86.M1.LinkBase
import ConLecheX86.Prove.F7.RecEtaCertM
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link

namespace ConLecheX86.F2.Prove.F7.RecEtaCert
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

variable {e : Bool} {k : KnotH} {fe : EnvV}

/-! ## `recEtaCertH` -/

/-- What `recEtaCertH` does once both checks pass with the count `n`. -/
noncomputable def goRest (e : Bool) (k : KnotH) (fe : EnvV) (d a b n : Nat) : RM Bool := do
  let tb ← k.inferIO d b
  match ← recEtaTeleHF2 e k fe n d b tb with
  | some lam => k.defeq d a lam
  | none => pure false

theorem cert_io {d a b : Nat} {σ : RState} (h : ioNeutralH a σ = .ok (false, σ)) :
    recEtaCertHF2 e k fe d a b σ = .ok (false, σ) := by
  unfold recEtaCertHF2
  rm_simp [h]

theorem cert_none {d a b : Nat} {σ : RState} (h : ioNeutralH a σ = .ok (true, σ))
    (hp : recEtaPartialH fe b σ = .ok (none, σ)) : recEtaCertHF2 e k fe d a b σ = .ok (false, σ) := by
  unfold recEtaCertHF2
  rm_simp [h, hp]

theorem cert_some {d a b n : Nat} {σ : RState} (h : ioNeutralH a σ = .ok (true, σ))
    (hp : recEtaPartialH fe b σ = .ok (some n, σ)) :
    recEtaCertHF2 e k fe d a b σ = goRest e k fe d a b n σ := by
  unfold recEtaCertHF2 goRest
  rm_simp [h, hp]
  rfl

theorem go_none {d a b n tb : Nat} {σ σ1 σ2 : RState} (h1 : k.inferIO d b σ = .ok (tb, σ1))
    (h2 : recEtaTeleHF2 e k fe n d b tb σ1 = .ok (none, σ2)) : goRest e k fe d a b n σ = .ok (false, σ2) := by
  unfold goRest
  rm_simp [h1, h2]

theorem go_some {d a b n tb lam : Nat} {r : Bool} {σ σ1 σ2 σ3 : RState} (h1 : k.inferIO d b σ = .ok (tb, σ1))
    (h2 : recEtaTeleHF2 e k fe n d b tb σ1 = .ok (some lam, σ2)) (h3 : k.defeq d a lam σ2 = .ok (r, σ3)) :
    goRest e k fe d a b n σ = .ok (r, σ3) := by
  unfold goRest
  rm_simp [h1, h2, h3]

end ConLecheX86.F2.Prove.F7.RecEtaCert
