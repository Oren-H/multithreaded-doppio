import ConLecheX86.Compose.Values.StepKeepsDecl
import ConLecheX86.Hand.Model.ResolveMark

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.KeepsFlagsTier
open ConLecheX86.Prove.F11.KnotKeepBodies
open ConLecheX86.Prove.F11.KnotKeepM3a

namespace ConLecheX86.Compose.Values.StepKeepsDecl

/-- **The marking resolve step keeps the declaration numbers** at `knotCore`: an accepted `resolveAtR` is
`resMarkH` with its store written back. -/
theorem resolveAtR_declR {mkB : EnvV → Bodies} {Kc : ColdI (knotCore mkB)} {fe : EnvV} {i : Handle}
    {σ σ' : RState} {u : Unit} (h : Arms.resolveAtR (knotCore mkB) Kc fe i σ = .ok (u, σ')) :
    DeclFlags σ.store σ'.store := by
  obtain ⟨st', hm, rfl⟩ := Arms.resolveAtR_store h
  exact ConLecheX86.Prove.F11.EnvKeepRead.Knot.resMarkH_decl hm

/-- **`checkConstantValAtR` keeps the declaration numbers**: `ccv_decl` with the marking resolve step. -/
theorem ccv_declR {mkB : EnvV → Bodies} (Kc : ColdI (knotCore mkB))
    (hk : ∀ fe : EnvV, Knot.KnotKeeps (knotH fe (mkB fe) knotFuel false))
    (fe : EnvV) (cv : CValH) (a b c : Bool) (σ σ' : RState) (v : Unit)
    (h : Arms.checkConstantValAtR (knotCore mkB) Kc fe cv a b c σ = .ok (v, σ')) :
    DeclFlags σ.store σ'.store := by
  simp only [Arms.checkConstantValAtR] at h
  repeat' split at h
  all_goals try cases h
  rename_i _x2 c1 hres _x1 ty c3 hinf _x0 ty2 hens
  exact DeclFlags.trans' (resolveAtR_declR hres)
    (DeclFlags.trans' ((hk fe).infer 0 cv.type c1 c3 ty hinf) (kDeclKeep_ensureSortK (hk fe) 0 ty c3 σ' ty2 hens))

/-- **`valueMR` keeps the declaration numbers and the environment**: `valueM_decl` with the marking resolve
step. -/
theorem valueM_declR {mkB : EnvV → Bodies} (Kc : ColdI (knotCore mkB))
    (hk : ∀ fe : EnvV, Knot.KnotKeeps (knotH fe (mkB fe) knotFuel false))
    (cv : CValH) (value : Handle) (σ σ' : DS (knotCore mkB)) (u : Unit)
    (h : Arms.valueMR (knotCore mkB) Kc cv value σ = .ok (u, σ')) :
    DeclFlags ((knotCore mkB).store σ.core) ((knotCore mkB).store σ'.core) ∧ σ'.env = σ.env := by
  simp only [Arms.valueMR] at h
  repeat' split at h
  all_goals try cases h
  rename_i _x2 c1 hres _x1 vt c2 hinf _x0 c3 hdq
  exact ⟨DeclFlags.trans' (resolveAtR_declR hres)
    (DeclFlags.trans' ((hk (EnvV.ofT σ.env σ.wk)).infer 0 value c1 c2 vt hinf)
      ((hk (EnvV.ofT σ.env σ.wk)).defeq 0 vt cv.type c2 c3 true hdq)), rfl⟩

end ConLecheX86.Compose.Values.StepKeepsDecl
