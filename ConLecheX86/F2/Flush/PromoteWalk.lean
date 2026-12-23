import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.Prove.F5c.Contracts
import ConLecheX86.Prove.Walk.Memo

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F5c (WalkCells)

namespace ConLecheX86.F2.Flush.Promote

/-- **The ghost of a call of the whole routine**: the promotion's, the generation word, the area's base and its words. -/
structure WalkArgs2 (V : Tables2) where
  x : PromoArgs2 V
  gen : BitVec 32
  wb : BitVec 64
  aws : List (BitVec 64)

variable [XHost]

/-- **The contract of `cap_promote`, the walk area in it.** -/
def capPromoteWC (V : Tables2) : Contract (WalkArgs2 V) where
  pre y t := (capPromoteC2 V).pre y.x t ∗ WalkCells t.regs.r14.toBitVec y.gen y.wb y.aws
  args y t := (capPromoteC2 V).args y.x t ∧ y.aws.length = aWords ∧ StampsLe y.gen y.aws ∧
    y.wb.toNat + 8 * aWords ≤ 2 ^ 64
  acc y t := (capPromoteC2 V).acc y.x t ∧ WrOK y.wb (8 * aWords)
  post y t s := (capPromoteC2 V).post y.x t s ∗ ∃∗ gen' : BitVec 32, ∃∗ aws' : List (BitVec 64),
    ⌜aws'.length = aWords ∧ StampsLe gen' aws'⌝ ∗ WalkCells t.regs.r14.toBitVec gen' y.wb aws'
  ends y t a s := (capPromoteC2 V).ends y.x t a s

/-- **What the text's `cap_promote` meets.** -/
abbrev CapPromoteMeetsW (V : Tables2) : Prop :=
  (capPromoteWC V).Meets 0 (Kraken.Labels.label! "cap_promote")

end ConLecheX86.F2.Flush.Promote
