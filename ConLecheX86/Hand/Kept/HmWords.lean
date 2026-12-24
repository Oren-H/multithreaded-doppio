import ConLecheX86.M3k.Model
import X86WP
import X86WP.Heap.Words
import X86WP.Heap.LendContract

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model

namespace ConLecheX86.Hand.Kept.HmW

/-- The places, each of eight bytes. -/
def offs : List Nat := [3744, 3752, 3760, 3768, 3824, 3832, 3848]

def cells (S : BitVec 64) (w : HmWords) : SepProp :=
  (((S + 3744#64) ↦₃₂ w.mqPlace) ∗ ((S + 3748#64) ↦₃₂ (0#32 : BitVec 32))) ∗ ((S + 3760#64) ↦₆₄ w.deepOpen) ∗
    ((S + 3768#64) ↦₆₄ w.deepSeen) ∗ ((S + 3824#64) ↦₆₄ w.mqGate) ∗ ((S + 3832#64) ↦₆₄ w.mqCred) ∗ ((S + 3848#64) ↦₆₄ w.headOn) ∗ ((S + 3752#64) ↦₆₄ w.sumOff)

/-- The zero words that the entry gives. -/
def zeros (S : BitVec 64) : SepProp :=
  ((S + 3744#64) ↦₆₄ 0#64) ∗ ((S + 3760#64) ↦₆₄ 0#64) ∗ ((S + 3768#64) ↦₆₄ 0#64) ∗ ((S + 3824#64) ↦₆₄ 0#64) ∗ ((S + 3832#64) ↦₆₄ 0#64) ∗
    ((S + 3848#64) ↦₆₄ 0#64) ∗ ((S + 3752#64) ↦₆₄ 0#64)

/-- The zero words are the words' cells at the entry. -/
theorem zeros_eq (S : BitVec 64) : zeros S = cells S {} := by
  unfold zeros cells
  rw [pointsTo64_halves (S + 3744#64) 0#64, show S + 3744#64 + 4#64 = S + 3748#64 by rw [BitVec.add_assoc]; rfl]
  rfl

theorem cells_noro (S : BitVec 64) (w : HmWords) : (cells S w).NoRO :=
  .sepConj (.sepConj (.pointsTo32 _ _) (.pointsTo32 _ _)) (.sepConj (.pointsTo64 _ _) (.sepConj (.pointsTo64 _ _) (.sepConj (.pointsTo64 _ _)
    (.sepConj (.pointsTo64 _ _) (.sepConj (.pointsTo64 _ _) (.pointsTo64 _ _))))))

end ConLecheX86.Hand.Kept.HmW
