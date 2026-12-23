import ConLecheX86.Compose.Bridge.FrontT
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.ResetIds
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Store.StoreTables2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Compose.Bridge.FrontTM
import ConLecheX86.F2.Compose.Bridge.LimbT
import ConLecheX86.F2.Prove.F10.BiInit.Whole
import ConLecheX86.F2.Compose.Bridge.FrontT
import ConLecheX86.F2.Prove.F10.FrMainC
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Model.Layout

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.F10.BiInit (BiTabs BiMakers0)
open ConLecheX86.F2.Prove.F10.FrMain (frV)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)
open ConLecheX86.Compose.Bridge (limbT_keep mkVC_limbT)
open ConLecheX86.F2.Compose.Bridge (limbT)

namespace ConLecheX86.F2.Compose.Bridge.FrontTM
open_if_ns ConLecheX86.Compose.Bridge.FrontTM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

/-- The limb space's size in words at the front, over the map: `M.cLimb / 8` (the layout's `S_LIMB_CAP`). -/
abbrev frontNL (M : LMap) : Nat := M.cLimb / 8

theorem frontNL_lt {M : LMap} {L : Nat} (hM : M.Is L) : frontNL M < 2 ^ 53 := by
  rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · show ConLecheX86.F2.Model.Layout.C_LIMB / 8 < 2 ^ 53
    unfold ConLecheX86.F2.Model.Layout.C_LIMB
    decide
  · show ConLecheX86.F2.Model.Layout.C_LIMB_SM / 8 < 2 ^ 53
    unfold ConLecheX86.F2.Model.Layout.C_LIMB_SM
    decide
variable [XHost]

def frontT (M : LMap) : BiTabs where
  V := ConLecheX86.F2.Compose.Bridge.limbT storeT2 (ConLecheX86.Prove.View.WholeM.limbW M.toLMap) (frontNL M)
  flag := fun hn hok hv => ⟨ConLecheX86.F2.Prove.F10.BiInit.wholeT.flag hn hok hv.1, hv.2⟩

end ConLecheX86.F2.Compose.Bridge.FrontTM
