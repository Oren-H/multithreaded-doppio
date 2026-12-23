import ConLecheX86.F2.Flush.Below.HkU5
import ConLecheX86.Hand.Model.ResolveMark
import ConLecheX86.Prove.F11.BelowKeep.Base
import ConLecheX86.Prove.F11.EnvKeepRead

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead

namespace ConLecheX86.Prove.F11.BelowKeep.TierLaw

open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.Knot

/-- R form of `ccvAt_extTop_knotCoreF2` (the marking resolve step). -/
theorem ccvAt_extTop_knotCoreF2R (L : Lim2) {mkB : EnvV → Bodies} (Kc : ConLecheX86.Model.ColdI (knotCoreF2 L mkB))
    (hk : ∀ fe : EnvV, KnotKeepsX (knotHF2 L fe (mkB fe) knotFuel false))
    (fe : EnvV) (cv : CValH) (a b c : Bool) (σ : RState) (v : Unit) (σ' : RState)
    (h : Arms.checkConstantValAtR (knotCoreF2 L mkB) Kc fe cv a b c σ = .ok (v, σ')) :
    ExtTop σ.store σ'.store := by
  simp only [Arms.checkConstantValAtR] at h
  repeat' split at h
  all_goals try cases h
  rename_i _x2 c1 hres _x1 ty c3 hinf _x0 ty2 hens
  obtain ⟨st', hm, rfl⟩ := Arms.resolveAtR_store hres
  exact (resMarkH_extTop hm).trans (((hk fe).infer 0 cv.type _ c3 ty hinf).trans
    (kExtKeep_ensureSortK (hk fe) 0 ty c3 σ' ty2 hens))

end ConLecheX86.Prove.F11.BelowKeep.TierLaw

namespace ConLecheX86.Prove.F11.KeepsFlagsTier

/-- R form of `ccvAt_keeps_knotCoreF2` (the marking resolve step). -/
theorem ccvAt_keeps_knotCoreF2R (L : Lim2) {mkB : EnvV → Bodies} (Kc : ConLecheX86.Model.ColdI (knotCoreF2 L mkB))
    (hk : ∀ fe : EnvV, Knot.KnotKeeps (knotHF2 L fe (mkB fe) knotFuel false))
    (fe : EnvV) (cv : CValH) (a b c : Bool) (σ : RState) (v : Unit) (σ' : RState)
    (h : Arms.checkConstantValAtR (knotCoreF2 L mkB) Kc fe cv a b c σ = .ok (v, σ')) :
    DeclFlags σ.store σ'.store := by
  simp only [Arms.checkConstantValAtR] at h
  repeat' split at h
  all_goals try cases h
  rename_i _x2 c1 hres _x1 ty c3 hinf _x0 ty2 hens
  obtain ⟨st', hm, rfl⟩ := Arms.resolveAtR_store hres
  exact DeclFlags.trans' (Knot.resMarkH_decl hm)
    (DeclFlags.trans' ((hk fe).infer 0 cv.type _ c3 ty hinf) (kDeclKeep_ensureSortK (hk fe) 0 ty c3 σ' ty2 hens))

end ConLecheX86.Prove.F11.KeepsFlagsTier
