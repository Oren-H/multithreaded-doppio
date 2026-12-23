import X86WP.Heap.LendContract

open Kraken.X64

set_option linter.unusedVariables false

open X86WP X86WP.Heap X86WP.Heap.Lend SepProp

namespace ConLecheX86.Prove.Heap

/-! ### `OffRoom` from the addresses a points-to assertion owns -/

theorem inRegion_of_sub {b1 b2 : BitVec 64} {l1 l2 : Nat} (hnw : b2.toNat + l2 ≤ 2 ^ 64)
    (hlo : b2.toNat ≤ b1.toNat) (hhi : b1.toNat + l1 ≤ b2.toNat + l2) :
    ∀ a, InRegion b1 l1 a → InRegion b2 l2 a := by
  intro a ha
  have h1 := a.isLt
  have h2 := b1.isLt
  have h3 := b2.isLt
  simp only [InRegion, BitVec.toNat_sub] at ha ⊢
  omega

end ConLecheX86.Prove.Heap
