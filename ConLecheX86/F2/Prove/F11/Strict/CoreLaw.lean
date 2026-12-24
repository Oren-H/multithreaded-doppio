import ConLecheX86.F2.Prove.F11.Strict.Head

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Link
open ConLecheX86.Prove.F11.Strict

namespace ConLecheX86.F2.Prove.F11.Strict.CoreLaw

variable {d : Nat} {α : Type}

/-- With nothing open every depth will do. -/
theorem sameUp_of {c : RM α} (h : St d c) : SameUp false c := fun s s' a hs hc hr => by
  obtain ⟨k, r⟩ := h s s' a hs hr
  exact ⟨k.strict, (r (by rw [hc]; exact Nat.zero_le _)).1⟩

theorem st_ensureSortK {K : KnotH} (hK : StKnot K) (d : Nat) (i : Handle) : St d (ensureSortK K d i) := by
  unfold ensureSortK
  refine st_bind (hK.whnf d i) (fun w => ?_)
  refine st_get_bind (fun _ => rfl) (fun s => ?_)
  split
  · exact st_pure _
  · exact st_throw _
  · exact st_throw _

theorem st_leqLH (u v : Handle) : St d (leqLHF2 u v) := by
  unfold leqLHF2
  refine st_bind (Levels.simplifyLH_st u) (fun _ => st_bind (Levels.simplifyLH_st v) (fun _ => st_get_bind (fun _ => rfl) (fun _ => ?_)))
  dsimp only
  split
  · exact st_pure _
  · exact Levels.leqSplit_st _ _ _

/-- **The core's law, given the bodies'.** -/
theorem knotLaw_of (L2 : Lim2) {mkB : EnvV → Bodies} (hB : ∀ fe, StBodies (mkB fe)) : KnotLawF2 L2 mkB := by
  have hK : ∀ V, StKnot (knotHF2 L2 V (mkB V) knotFuel false) := fun V => Knot.st_knotH L2 V (hB V) _ false
  exact ⟨fun V d h => sameUp_of ((hK V).infer d h), fun V d h p => sameUp_of ((hB V).inferW false _ (hK V) d h p),
    fun V d h => sameUp_of (st_ensureSortK (hK V) d h), fun V d x y => sameUp_of ((hK V).defeq d x y),
    fun V d h => sameUp_of ((hK V).whnf d h), fun u v => sameUp_of (d := 0) (Levels.isEquivLH_st u v), fun u v => sameUp_of (d := 0) (st_leqLH u v)⟩

end ConLecheX86.F2.Prove.F11.Strict.CoreLaw
