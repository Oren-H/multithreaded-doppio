import ConLecheX86.Compose.Bridge.RfvK
import ConLecheX86.Prove.F11.RappPolicy

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.F7 ConLecheX86.Prove.View ConLecheX86.Prove.Kept ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Replace
open ConLecheX86.Compose.Bridge (withArea meets_area freshT wTg dwT FreshFrom storeStep_of_fresh)
open ConLecheX86.Compose.Bridge.RfvK

namespace ConLecheX86.Compose.Bridge.RappK

variable [XHost]

omit [XHost] in
/-- The entry's memory, reordered (as `perm_pre`, the names `O` beside the walk words). -/
theorem perm_pre (A B C D E W1 W2 W3 Lm Fu To O M : SepProp) :
    ((A ∗ B ∗ C ∗ D ∗ E ∗ W1 ∗ W2 ∗ W3) ∗ (Lm ∗ Fu ∗ To) ∗ O ∗ M) =
      (((A ∗ B ∗ (Lm ∗ W2 ∗ W1 ∗ W3) ∗ O) ∗ M) ∗ C ∗ D ∗ E ∗ Fu ∗ To) := by
  ac_nf

omit [XHost] in
/-- The return's memory, reordered. -/
theorem perm_post (A B C D E W1 W2 W3 Lm Fu To O M : SepProp) :
    (A ∗ B ∗ (Lm ∗ W2 ∗ W1 ∗ W3) ∗ O ∗ M ∗ C ∗ D ∗ E ∗ Fu ∗ To) =
      ((A ∗ B ∗ C ∗ D ∗ E ∗ W1 ∗ W2 ∗ W3) ∗ (Lm ∗ Fu ∗ To) ∗ O ∗ M) := by
  ac_nf

section Knot

variable (L : WholeLaws)

end Knot

end ConLecheX86.Compose.Bridge.RappK
