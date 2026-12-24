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

end ConLecheX86.Compose.Values.StepKeepsDecl
