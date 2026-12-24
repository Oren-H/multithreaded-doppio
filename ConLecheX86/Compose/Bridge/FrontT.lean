import ConLecheX86.Compose.Bridge.LimbT
import ConLecheX86.Prove.F10.BiInit.Whole
import ConLecheX86.Prove.F10.FrMainC
import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.F10.BiInit.MakerModel

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F10.BiInit (BiTabs wholeT)
open ConLecheX86.Prove.F10.FrMain (frV)

namespace ConLecheX86.Compose.Bridge

/-- The limb space's size in words at the front: `C_LIMB / 8` (the layout's `S_LIMB_CAP`). -/
abbrev frontNL : Nat := ConLecheX86.Model.Layout.C_LIMB / 8

variable [XHost]

/-- **The front's tables**: the store's other tables `storeT` with the limb space at
`limbW S` (`S + W_LIMB`), `C_LIMB / 8` words. It is the front's tier because the parse writes limbs
(`nat_from_dec`); `BiInit.wholeT` has no limb cells, and a front stated there cannot be supplied with `pg_line`. -/
def frontT : BiTabs where
  V := limbT storeT ConLecheX86.Prove.View.limbW frontNL
  flag := fun hn hok hv => ⟨wholeT.flag hn hok hv.1, hv.2⟩

omit [XHost] in
theorem limb_out (A B L E : SepProp) : (A ∗ ((B ∗ L) ∗ E)) = ((A ∗ (B ∗ E)) ∗ L) := by
  rw [sepConj_assoc A (B ∗ E) L, sepConj_right_comm B E L]

end ConLecheX86.Compose.Bridge
