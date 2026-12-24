import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.M3c.Whnf
import ConLecheX86.M3b.Ops
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.U5
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.WhnfModel

open Kraken.X64

open ConLecheX86.Model ConLeche

namespace ConLecheX86.F2.Prove.F7.Whnf
open_if_ns ConLecheX86.Prove.F7.Whnf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

/-! ## The runs of `slotH` -/

/-! ## One iteration of the loop -/

section Loop

variable {k : KnotH} {fe : EnvV} {d mf : Nat} {cur e₁ r : Handle} {σ σ₁ σ₂ σ₃ : RState}

/-- A computed literal is the answer. -/
theorem loop_lit (h1 : k.whnfCore false d cur σ = .ok (e₁, σ₁))
    (h2 : M3c.reduceNatHMkF2 k fe d e₁ σ₁ = .ok (some r, σ₂)) (h3 : M3c.isLitH r σ₂ = .ok (true, σ₂)) :
    M3c.whnfLoopFHF2 k fe d (mf + 1) cur σ = .ok (r, σ₂) := by
  simp [M3c.whnfLoopFHF2, h1, h2, h3, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]

/-- A computed non-literal goes on. -/
theorem loop_nat (h1 : k.whnfCore false d cur σ = .ok (e₁, σ₁))
    (h2 : M3c.reduceNatHMkF2 k fe d e₁ σ₁ = .ok (some r, σ₂)) (h3 : M3c.isLitH r σ₂ = .ok (false, σ₂)) :
    M3c.whnfLoopFHF2 k fe d (mf + 1) cur σ = M3c.whnfLoopFHF2 k fe d mf r σ₂ := by
  simp [M3c.whnfLoopFHF2, h1, h2, h3, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]

/-- One delta unfolding goes on. -/
theorem loop_unfold (h1 : k.whnfCore false d cur σ = .ok (e₁, σ₁))
    (h2 : M3c.reduceNatHMkF2 k fe d e₁ σ₁ = .ok (none, σ₂))
    (h3 : M3c.unfoldFusedHF2 fe e₁ σ₂ = .ok (some r, σ₃)) :
    M3c.whnfLoopFHF2 k fe d (mf + 1) cur σ = M3c.whnfLoopFHF2 k fe d mf r σ₃ := by
  simp [M3c.whnfLoopFHF2, h1, h2, h3, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]

/-- No step: the whnfCore answer is the answer. -/
theorem loop_stuck (h1 : k.whnfCore false d cur σ = .ok (e₁, σ₁))
    (h2 : M3c.reduceNatHMkF2 k fe d e₁ σ₁ = .ok (none, σ₂))
    (h3 : M3c.unfoldFusedHF2 fe e₁ σ₂ = .ok (none, σ₃)) :
    M3c.whnfLoopFHF2 k fe d (mf + 1) cur σ = .ok (e₁, σ₃) := by
  simp [M3c.whnfLoopFHF2, h1, h2, h3, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]

end Loop

/-- The rest of the whnf slot's run from the loop head: the loop from `cur` with fuel `mf`, then the put. -/
noncomputable def tailH (k : KnotH) (fe : EnvV) (d : Nat) (put : Handle → Handle → RM Unit) (i : Handle) (mf : Nat)
    (cur : Handle) : RM Handle := do
  let r ← M3c.whnfLoopFHF2 k fe d mf cur
  put i r
  pure r

theorem tailH_eq {k : KnotH} {fe : EnvV} {d : Nat} {put : Handle → Handle → RM Unit} {i : Handle} {mf : Nat}
    {cur : Handle} {σ : RState} :
    tailH k fe d put i mf cur σ =
      (match M3c.whnfLoopFHF2 k fe d mf cur σ with
       | .ok (r, σ') => ConLecheX86.Prove.F7.Whnf.putRet put i r σ'
       | .error e => .error e) := by
  simp only [tailH, ConLecheX86.Prove.F7.Whnf.putRet, bind, StateT.bind, Except.bind]
  rcases M3c.whnfLoopFHF2 k fe d mf cur σ with _ | ⟨r, σ'⟩ <;> rfl

section Tail

variable {k : KnotH} {fe : EnvV} {d mf : Nat} {put : Handle → Handle → RM Unit} {i cur e₁ r : Handle}
  {σ σ₁ σ₂ σ₃ : RState}

theorem tail_nat (h1 : k.whnfCore false d cur σ = .ok (e₁, σ₁))
    (h2 : M3c.reduceNatHMkF2 k fe d e₁ σ₁ = .ok (some r, σ₂)) (h3 : M3c.isLitH r σ₂ = .ok (false, σ₂)) :
    tailH k fe d put i (mf + 1) cur σ = tailH k fe d put i mf r σ₂ := by
  rw [tailH_eq, tailH_eq, loop_nat h1 h2 h3]

theorem tail_lit (h1 : k.whnfCore false d cur σ = .ok (e₁, σ₁))
    (h2 : M3c.reduceNatHMkF2 k fe d e₁ σ₁ = .ok (some r, σ₂)) (h3 : M3c.isLitH r σ₂ = .ok (true, σ₂)) :
    tailH k fe d put i (mf + 1) cur σ = ConLecheX86.Prove.F7.Whnf.putRet put i r σ₂ := by
  rw [tailH_eq, loop_lit h1 h2 h3]

theorem tail_unfold (h1 : k.whnfCore false d cur σ = .ok (e₁, σ₁))
    (h2 : M3c.reduceNatHMkF2 k fe d e₁ σ₁ = .ok (none, σ₂))
    (h3 : M3c.unfoldFusedHF2 fe e₁ σ₂ = .ok (some r, σ₃)) :
    tailH k fe d put i (mf + 1) cur σ = tailH k fe d put i mf r σ₃ := by
  rw [tailH_eq, tailH_eq, loop_unfold h1 h2 h3]

theorem tail_stuck (h1 : k.whnfCore false d cur σ = .ok (e₁, σ₁))
    (h2 : M3c.reduceNatHMkF2 k fe d e₁ σ₁ = .ok (none, σ₂))
    (h3 : M3c.unfoldFusedHF2 fe e₁ σ₂ = .ok (none, σ₃)) :
    tailH k fe d put i (mf + 1) cur σ = ConLecheX86.Prove.F7.Whnf.putRet put i e₁ σ₃ := by
  rw [tailH_eq, loop_stuck h1 h2 h3]

end Tail

end ConLecheX86.F2.Prove.F7.Whnf
