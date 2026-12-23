import X86WP.Mech.Conseq
import ConLecheX86.Prove.F10.BiInit.Whole
import ConLecheX86.Prove.Store.MkBVar
import ConLecheX86.Prove.Store.MakerC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F10.BiInit

variable [XHost]

omit [XHost] in
theorem ac_bv_post (A X Y E : SepProp) : ((A ∗ X) ∗ (Y ∗ E)) = (A ∗ ((X ∗ Y) ∗ E)) := by
  rw [sepConj_assoc A X (Y ∗ E), sepConj_assoc X Y E]

end ConLecheX86.Prove.F10.BiInit
