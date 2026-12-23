import ConLecheX86.Prove.F7.UnfoldDefC
import ConLecheX86.M3b.Runs

open Kraken.X64

open ConLeche
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link

namespace ConLecheX86.Prove.F7.UnfoldDef

variable {fe : EnvV}

theorem appFn_ok {x h : Handle} {σ : RState} (h1 : Red.appFnS σ.store x = some h) :
    Red.appFn x σ = .ok (h, σ) := by
  unfold Red.appFn Red.readS
  rm_simp [h1]

theorem appArgs_ok {x : Handle} {args : List Handle} {σ : RState} (h1 : Red.appArgsAccS σ.store x [] = some args) :
    Red.appArgs x σ = .ok (args, σ) := by
  unfold Red.appArgs Red.readS
  rm_simp [h1]

/-- No arguments: the spine is its head, the argument list is empty. -/
theorem args_zero {st : Store} {e : Handle} (h : Red.numArgsS st e 0 = some 0) : Red.appArgsAccS st e [] = some [] := by
  unfold Red.numArgsS at h
  unfold Red.appArgsAccS
  cases hv : st.viewE? e with
  | none => rw [hv] at h; cases h
  | some v =>
    rw [hv] at h
    cases v with
    | app f a =>
      simp only at h
      split at h
      · rename_i hf
        have := numArgsS_ge (st := st) (h := f) (n := 1) h
        omega
      · cases h
    | _ => rfl
where
  numArgsS_ge {st : Store} : ∀ {h n m : Nat}, Red.numArgsS st h n = some m → n ≤ m := by
    intro h n m hh
    induction h using Nat.strongRecOn generalizing n with
    | _ h ih =>
      unfold Red.numArgsS at hh
      cases hv : st.viewE? h with
      | none => rw [hv] at hh; cases hh
      | some v =>
        rw [hv] at hh
        cases v with
        | app f a =>
          simp only at hh
          split at hh
          · rename_i hf
            have := ih f hf hh
            omega
          · cases hh
        | _ => simp only at hh; cases hh; exact Nat.le_refl _

end ConLecheX86.Prove.F7.UnfoldDef
