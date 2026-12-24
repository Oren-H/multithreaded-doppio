import ConLecheX86.Prove.Store.StoreTables
import ConLecheX86.Prove.Store.FixMakers
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Compose.Bridge.B11

variable [XHost]

/-- **Any reservation**: a contract met with reservation `0` is met with every reservation `d`. -/
theorem meets_any {α : Type} {c : Contract α} {e : Int64} (h : c.Meets 0 e) (d : Nat) : c.Meets d e := by
  by_cases hd : d < 2 ^ 64
  · exact h.mono_room (Nat.zero_le d) hd
  · exact Contract.Meets.of_large (by omega) e

omit [XHost] in
/-- The pre's cells reordered: the store's cells, T_GEN's cells and the extra cells first, the frame last. -/
theorem pre_shuffle (P Q F E : SepProp) : (P ∗ ((Q ∗ F) ∗ E)) = (((P ∗ Q) ∗ E) ∗ F) := by
  rw [sepConj_assoc Q F E, sepConj_comm F E, ← sepConj_assoc Q E F, ← sepConj_assoc P (Q ∗ E) F,
    ← sepConj_assoc P Q E]

omit [XHost] in
/-- The post's cells reordered: T_GEN's new cells beside the frame, the extra cells last. -/
theorem post_shuffle (Q E F : SepProp) : (Q ∗ (E ∗ F)) = ((Q ∗ F) ∗ E) := by
  rw [sepConj_comm E F, ← sepConj_assoc]

end ConLecheX86.Compose.Bridge.B11
