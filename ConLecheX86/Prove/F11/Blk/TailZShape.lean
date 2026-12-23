import ConLecheX86.Prove.F11.Blk.ReadBlockModel

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.Prove.F11.Blk.TailZShape

/-! ## Lists: a slice of a `flatMap` -/

/-! ## The CS words of `ib_ctor_groups`, group by group -/

variable {σ : Type} [IndCtx σ]

end ConLecheX86.Prove.F11.Blk.TailZShape

/-! ## The two read-back structures at an exit of rb27-rb29 -/

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.F11 (lo32 hi32 RO InRO shRecs TierI IArgs)

namespace ConLecheX86.Prove.F11.Blk.RbTail

open ConLecheX86.Prove.F11.Blk.TailZShape

variable [XHost] (T : TierI) {nd : Nat}

/-! ### Words -/

/-! ### The members -/

/-! ### The rules of the recursors, read in BLOCK -/

omit [XHost] in
/-- Rule `i` of a recursor's rules at word `p` of BLOCK. -/
theorem rulesAt_get {ws : List (BitVec 64)} : ∀ {p : Nat} {rs : List RecRuleH}, F1.Decl.RulesAt ws p rs →
    ∀ i (hi : i < rs.length), (ws.getD (p + 2 * i) 0#64).toNat = (rs[i]).ctor + 2 ^ 32 * (rs[i]).nfields ∧
      (rs[i]).ctor < 2 ^ 32 ∧ (ws.getD (p + 2 * i + 1) 0#64).toNat = (rs[i]).rhs
  | _, [], _, i, hi => absurd hi (Nat.not_lt_zero _)
  | p, ru :: rs, h, 0, _ => by
    obtain ⟨h1, h2, h3, -, -⟩ := h
    simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero]
    exact ⟨h1, h2, h3⟩
  | p, ru :: rs, h, i + 1, hi => by
    obtain ⟨-, -, -, -, h5⟩ := h
    have ih := rulesAt_get h5 i (by simp only [List.length_cons] at hi; omega)
    simp only [List.getElem_cons_succ]
    rw [show p + 2 * (i + 1) = p + 2 + 2 * i by omega]
    exact ih

end ConLecheX86.Prove.F11.Blk.RbTail
