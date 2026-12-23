import ConLecheX86.Prove.F11.Leaf.CtorResidModel
import ConLecheX86.F2.Model2.Copy1

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Leaf.CtorResid

open ConLecheX86.Prove.F11.Leaf.CtorResid (bind_run)

section Gen

variable {σ : Type} [IndCtx σ]

/-- **The model's run, from its pieces** (the reads at the store after the two interns). -/
theorem resid_run {T : Handle} {lps : List Handle} {nP o nIdx : Nat} {cbody : Handle} {s0 s1 s2 s3 : σ}
    {us hd hh : Handle} {as ps : List Handle}
    (h1 : (paramLevelsMkF2 lps : AM σ Handle) s0 = .ok (us, s1))
    (h2 : (internEF2 (.const T us) : AM σ Handle) s1 = .ok (hd, s2))
    (h3 : (getAppFn coreWalkFuel cbody : AM σ Handle) s2 = .ok (hh, s2))
    (h4 : (getAppArgs coreWalkFuel cbody : AM σ (List Handle)) s2 = .ok (as, s2))
    (h5 : (structPsAtF2 o nP : AM σ (List Handle)) s2 = .ok (ps, s3)) :
    (structCtorResidOkMkF2 T lps nP o nIdx cbody : AM σ Bool) s0 =
      .ok ((hh == hd && as.length == nP + nIdx && as.take ps.length == ps), s3) := by
  unfold structCtorResidOkMkF2
  rw [bind_run h1, bind_run h2, bind_run h3, bind_run h4, bind_run h5]
  rfl

/-! ## The parameter bvars: the rest of `structPsAtF2`'s run -/

noncomputable def psRest (o nP n k : Nat) (pre : List Handle) : AM σ (List Handle) := do
  let r ← structPsAt.goF2 o nP n k
  pure (pre ++ r)

theorem psRest_init (o nP : Nat) (s : σ) :
    (structPsAtF2 o nP : AM σ (List Handle)) s = (psRest o nP nP 0 [] : AM σ (List Handle)) s := by
  unfold psRest structPsAtF2
  simp only [List.nil_append, bind_pure]

theorem psRest_step {o nP n k : Nat} {pre : List Handle} {s s' : σ} {b : Handle}
    (hb : (internEF2 (.bvar (o + nP - 1 - k)) : AM σ Handle) s = .ok (b, s')) :
    (psRest o nP (n + 1) k pre : AM σ (List Handle)) s = (psRest o nP n (k + 1) (pre ++ [b]) : AM σ _) s' := by
  unfold psRest
  simp only [structPsAt.goF2, bind_assoc, pure_bind]
  rw [bind_run hb]
  simp only [List.append_assoc, List.singleton_append]

theorem psRest_zero (o nP k : Nat) (pre : List Handle) (s : σ) :
    (psRest o nP 0 k pre : AM σ (List Handle)) s = .ok (pre, s) := by
  unfold psRest
  simp only [structPsAt.goF2, pure_bind, List.append_nil]
  rfl

end Gen

end ConLecheX86.F2.Prove.F11.Leaf.CtorResid
