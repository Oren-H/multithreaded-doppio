import ConLecheX86.F2.Compose.Bridge.B21
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.F0.LayoutMap

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Bridge.B21M

variable [XHost]

/-- **The bvar maker's laws at the map's whole view**: the frame is
T_GEN's cells; the new image keeps T_GEN's image and the payload units. -/
def bvarLawsWholeM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ConLecheX86.F2.Compose.Bridge.B21.BvarLaws (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) where
  bv tv := tv.bv
  fr S tv := GenCells S tv.gen
  cells _ _ := entails_refl _
  ok _ _ _ h := h.1
  acc _ _ h := h.1
  made _ _ _ _ _ tv bv' _ _ hok _ hsok hmk _ hbo hgr hbase _ :=
    ⟨⟨bv', tv.gen⟩,
      ⟨hbo, hok.2.1.of_intern2_nonGen hsok.wf rfl hmk, PayloadOK2.of_intern_nonGen hok.2.2 hsok rfl hmk hgr⟩,
      ⟨hbase, rfl, rfl⟩, entails_refl _⟩

end ConLecheX86.F2.Compose.Bridge.B21M
