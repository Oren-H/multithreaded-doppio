import ConLecheX86.F2.Compose.ValueViewsM
import ConLecheX86.F2.Compose.Values.ArmsGeoM

open Kraken.X64

open ConLecheX86.Model (Lim2)
open ConLecheX86.F2.Prove.F9.IfaceWhole (DG)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Compose.Values.F9PinsCapM

variable [X86WP.XHost] (L2 : Lim2) (M : LMap) (Lw : Nat)

/-- **The pins area at the assembly's outer**: `g.o.1` is the `theOuter` factor of the capped product and `.1`
within it is the pins ghost, so `.W` is the area. -/
def areaCap (g : DG (ConLecheX86.F2.Compose.ValueM.outerAt L2 M Lw)) : BitVec 64 := g.o.1.1.W

/-- **`Grows` keeps the area at the assembly's outer**, in the form the arm asks (`area g = area g'`): the pins
part's own `o'.W = o.W` conjunct, read through the capped product. -/
theorem areaCap_keep {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat}
    {preB : ByteArray} (L : ConLecheX86.F2.Prove.F9.IfaceWhole.IfaceWholeLawsR L2 rd room cap preB)
    (i0 : ConLecheX86.Prove.Store.StoreTImg) :
    ∀ σ g σ' g',
      (ConLecheX86.F2.Compose.Values.ArmsGeoM.armsGeoM M
        (ConLecheX86.F2.Compose.ValueM.outerAt L2 M Lw) L i0).Grows σ g σ' g' →
      areaCap L2 M Lw (show DG (ConLecheX86.F2.Compose.ValueM.outerAt L2 M Lw) from g) =
        areaCap L2 M Lw (show DG (ConLecheX86.F2.Compose.ValueM.outerAt L2 M Lw) from g') := by
  intro σ g σ' g' hg
  change ConLecheX86.F2.Prove.F9.IfaceWhole.GrowsW (ConLecheX86.F2.Compose.ValueM.outerAt L2 M Lw) σ g σ' g' at hg
  exact (hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1.2.1).symm

end ConLecheX86.F2.Compose.Values.F9PinsCapM
