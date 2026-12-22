import ConLecheX86.Prove.F11.Leaf.FamTeleModel
import ConLecheX86.F2.Model2.Copy1

namespace ConLecheX86.F2.Prove.F11.Leaf.FamTeleModel

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.Leaf.FamTeleModel (bind_ok bind_of tagN tagOf_eq viewSort_eq)

variable {σ : Type} [IndCtx σ]

/-- **The stored type shows its sort** (`piResult` answers a sort node): `familyTelescopeF2` answers the stored
type, the state kept. -/
theorem fam_sort {mode : ConLeche.CheckMode} {fe : EnvV} {cv : CValH} {caps : IndCapsH} {s : σ}
    {r u : Handle} (hpr : (piResult coreWalkFuel cv.type : AM σ Handle) s = .ok (r, s))
    (hv : (IndCtx.store s).viewE? r = some (.sort u)) :
    (familyTelescopeF2 mode fe cv caps : AM σ Handle) s = .ok (cv.type, s) := by
  have hf : (formerResSortSh cv.type : AM σ (Option Handle)) s = .ok (some u, s) := by
    unfold formerResSortSh
    rw [bind_of hpr, bind_of (tagOf_eq hv)]
    have hb : (tagN (.sort u) == ETag.sort) = true := rfl
    rw [if_pos hb, bind_of (viewSort_eq hv)]
    rfl
  have hd : (formerDefHeaded cv : AM σ Bool) s = .ok (false, s) := by
    unfold formerDefHeaded
    rw [bind_of hf]
    rfl
  unfold familyTelescopeF2
  rw [bind_of hd]
  rfl

theorem fam_headed {mode : ConLeche.CheckMode} {fe : EnvV} {cv : CValH} {caps : IndCapsH} {s s1 s2 s3 : σ}
    {r : Handle} {v : NodeE} (hns : ∀ u, v ≠ .sort u)
    (hpr : (piResult coreWalkFuel cv.type : AM σ Handle) s = .ok (r, s))
    (hv : (IndCtx.store s).viewE? r = some v) {bs : List Handle} {lv srt ty : Handle}
    (hw : (whnfTelescopeF2 mode fe 0 (caps.nparams + caps.nIdx) cv.type [] : AM σ _) s = .ok ((bs, lv), s1))
    (hs : (internSortEF2 lv : AM σ Handle) s1 = .ok (srt, s2))
    (hc : (closeTelescopeF2 bs 0 srt : AM σ Handle) s2 = .ok (ty, s3)) :
    (familyTelescopeF2 mode fe cv caps : AM σ Handle) s = .ok (ty, s3) := by
  have hf : (formerResSortSh cv.type : AM σ (Option Handle)) s = .ok (none, s) := by
    unfold formerResSortSh
    rw [bind_of hpr, bind_of (tagOf_eq hv)]
    have hb : ¬ (tagN v == ETag.sort) = true := by
      cases v <;> simp [tagN] at hns ⊢
    rw [if_neg hb]
    rfl
  have hd : (formerDefHeaded cv : AM σ Bool) s = .ok (true, s) := by
    unfold formerDefHeaded
    rw [bind_of hf]
    rfl
  unfold familyTelescopeF2
  rw [bind_of hd]
  show (reducedFormerF2 mode fe cv (caps.nparams + caps.nIdx) >>= fun cvR => pure cvR.type) s = _
  unfold reducedFormerF2
  rw [bind_assoc, bind_of hw]
  simp only [bind_assoc]
  rw [bind_of hs, bind_of hc]
  rfl

end ConLecheX86.F2.Prove.F11.Leaf.FamTeleModel
