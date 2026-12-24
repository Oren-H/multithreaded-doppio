module

public import ConLeche.Kernel.Core

@[expose] public section

namespace ConLecheX86.Link.RoundBudget

/-- The rounds that a run of its own may take. It is kept folded: a recursion over it must not be unfolded. -/
@[irreducible] def ownRounds : Nat := 2 ^ 61

theorem ownRounds_eq : ownRounds = 2305843009213693952 := by unfold ownRounds; rfl

end ConLecheX86.Link.RoundBudget
