import ConLecheX86.Prove.F9.EnsureSort
import ConLecheX86.Prove.F11.KCallees

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11

namespace ConLecheX86.Compose.Bridge.B13

/-! ## The model side -/

/-- **The two models agree on every successful run**: M3b's `ensureSortH` and M3k's `ensureSortK` both run `whnf`
and answer the level handle of a sort; they differ only in the stop of anything else. -/
theorem ensureSortK_of_H {k : KnotH} {d : Nat} {i : Handle} {σ : RState} {p : Handle × RState}
    (h : ensureSortH k d i σ = .ok p) : ensureSortK k d i σ = .ok p := by
  cases hw : k.whnf d i σ with
  | error err =>
    exfalso
    simp [ensureSortH, bind, StateT.bind, hw, Except.bind] at h
  | ok q =>
    obtain ⟨w, σ1⟩ := q
    rw [ConLecheX86.Prove.F9.ESort.ensureSortH_run hw] at h
    cases hv : σ1.store.viewE? w with
    | none => rw [hv] at h; simp at h
    | some v =>
      cases v with
      | sort u =>
        rw [hv] at h
        simp only [Except.ok.injEq] at h
        subst h
        simp [ensureSortK, bind, StateT.bind, hw, Except.bind, hv, get, getThe, MonadStateOf.get, StateT.get,
          Pure.pure, StateT.pure, Except.pure]
      | _ => rw [hv] at h; simp at h

section Machine

variable [XHost]

/-! ## The bridge, for any model that agrees with `ensureSortH` at every tower -/

/-! ## `ensureSortKC` with its model at the ghost's tower -/

end Machine

end ConLecheX86.Compose.Bridge.B13
