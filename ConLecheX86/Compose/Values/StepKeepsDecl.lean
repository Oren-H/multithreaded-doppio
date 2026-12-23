import ConLecheX86.Prove.F11.KeepsFlagsTier
import ConLecheX86.Prove.F11.KnotKeepBodies
import ConLecheX86.Prove.F11.KnotKeepM3a

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.KeepsFlagsTier
open ConLecheX86.Prove.F11.KnotKeepBodies
open ConLecheX86.Prove.F11.KnotKeepM3a

namespace ConLecheX86.Compose.Values.StepKeepsDecl

/-! ## The three conjuncts, for every `knotCore` whose knot keeps the numbers -/

theorem ccv_decl {mkB : EnvV → Bodies} (Kc : ColdI (knotCore mkB))
    (hk : ∀ fe : EnvV, Knot.KnotKeeps (knotH fe (mkB fe) knotFuel false))
    (fe : EnvV) (cv : CValH) (a b c : Bool) (σ σ' : RState) (v : Unit)
    (h : Arms.checkConstantValAt (knotCore mkB) Kc fe cv a b c σ = .ok (v, σ')) :
    DeclFlags σ.store σ'.store :=
  ccvAt_keeps_knotCore Kc hk fe cv a b c σ v σ' h

/-- **`valueM` keeps the declaration numbers**: the guards are pure reads of
the store, `resolveAt` hands its state back, and the two runs that move it are the knot's `infer` and
`defeq`. -/
theorem valueM_decl {mkB : EnvV → Bodies} (Kc : ColdI (knotCore mkB))
    (hk : ∀ fe : EnvV, Knot.KnotKeeps (knotH fe (mkB fe) knotFuel false))
    (cv : CValH) (value : Handle) (σ σ' : DS (knotCore mkB)) (u : Unit)
    (h : Arms.valueM (knotCore mkB) Kc cv value σ = .ok (u, σ')) :
    DeclFlags ((knotCore mkB).store σ.core) ((knotCore mkB).store σ'.core) ∧ σ'.env = σ.env := by
  simp only [Arms.valueM] at h
  repeat' split at h
  all_goals try cases h
  rename_i _x2 c1 hres _x1 vt c2 hinf _x0 c3 hdq
  rw [resolveAt_state hres] at hinf
  exact ⟨DeclFlags.trans'
    ((hk (EnvV.ofT σ.env σ.wk)).infer 0 value σ.core c2 vt hinf)
    ((hk (EnvV.ofT σ.env σ.wk)).defeq 0 vt cv.type c2 c3 true hdq), rfl⟩

/-- **`propM` keeps the declaration numbers**: the knot's `infer`, then
`ensureSortK`, then the pure intern of the zero level, then `isEquivL`. -/
theorem propM_decl {mkB : EnvV → Bodies}
    (hk : ∀ fe : EnvV, Knot.KnotKeeps (knotH fe (mkB fe) knotFuel false))
    (cv : CValH) (σ σ' : DS (knotCore mkB)) (u : Unit)
    (h : Arms.propM (knotCore mkB) cv σ = .ok (u, σ')) :
    DeclFlags ((knotCore mkB).store σ.core) ((knotCore mkB).store σ'.core) ∧ σ'.env = σ.env := by
  simp only [Arms.propM] at h
  repeat' split at h
  all_goals try cases h
  rename_i _x2 ty c1 hinf _x1 lu c2 hens _x0 z st3 hz c4 heq
  refine ⟨DeclFlags.trans'
      ((hk (EnvV.ofT σ.env σ.wk)).infer 0 cv.type σ.core ty _x2 c1)
      (DeclFlags.trans'
        (kDeclKeep_ensureSortK (hk (EnvV.ofT σ.env σ.wk)) 0 _x2 ty lu _x1 c2)
        (DeclFlags.trans' (intern_flags st3)
          (kDeclKeep_isEquivLH _x1 _x0 ((knotCore mkB).withStore lu z) c4 (some true) heq))), rfl⟩

/-! ## At the working model's core `CW` -/

/-- The knot of the working model keeps the numbers at every view, with no hypothesis
(`KnotKeepBodies.knotKeeps_m3`). -/
theorem knotKeeps_CW (fe : EnvV) : Knot.KnotKeeps (knotH fe (m3Bodies fe) knotFuel false) :=
  knotKeeps_m3 fe knotFuel false

end ConLecheX86.Compose.Values.StepKeepsDecl
