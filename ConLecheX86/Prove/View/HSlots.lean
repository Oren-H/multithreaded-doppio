import ConLecheX86.M6.BiRunLink
import ConLecheX86.M6.BiTable

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Builtin ConLecheX86.Link

namespace ConLecheX86.Prove.View

/-- The ghost slots of THE pinned table: what each built-in slot of the H area stands for. -/
def biGhostH : Nat → Option BV :=
  match runG biStrs biSteps ⟨emptyG, []⟩ with
  | some g => g.H
  | none => emptyG

/-- **The H area's built-in slots**: 4096 slots; every slot the pinned table's ghost run defines holds a
handle that decodes to that value. -/
def BiSlotsOK (st : Store) (hs : List (BitVec 32)) : Prop :=
  hs.length = cBIH ∧ ∀ i v, biGhostH i = some v → Dec st (hs.getD i 0).toNat v

/-- The ghost run of the pinned table succeeds, at `biGhostH`. -/
theorem biGhost_run : ∃ g, runG biStrs biSteps ⟨emptyG, []⟩ = some g ∧ g.H = biGhostH := by
  obtain ⟨g, hg, -⟩ := Option.bind_eq_some_iff.mp biTable_ok
  refine ⟨g, hg, ?_⟩
  unfold biGhostH
  rw [hg]

end ConLecheX86.Prove.View
