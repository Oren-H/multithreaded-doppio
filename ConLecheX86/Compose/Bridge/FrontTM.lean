import ConLecheX86.Compose.Bridge.FrontT
import ConLecheX86.Prove.View.WholeM
import ConLecheX86.Prove.F0.LayoutMap

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F10.BiInit (BiTabs BiMakers wholeT)
open ConLecheX86.Prove.F10.FrMain (frV)
open ConLecheX86.Prove.F0.LayoutMap (LMap full)
open ConLecheX86.Compose.Bridge (limbT limbT_keep mkVC_limbT)

namespace ConLecheX86.Compose.Bridge.FrontTM

/-- The limb space's size in words at the front, over the map: `M.cLimb / 8` (the layout's `S_LIMB_CAP`). -/
abbrev frontNL (M : LMap) : Nat := M.cLimb / 8

variable [XHost]

def frontT (M : LMap) : BiTabs where
  V := limbT storeT (ConLecheX86.Prove.View.WholeM.limbW M) (frontNL M)
  flag := fun hn hok hv => ⟨wholeT.flag hn hok hv.1, hv.2⟩

end ConLecheX86.Compose.Bridge.FrontTM
