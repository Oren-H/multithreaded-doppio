import ConLecheX86.Compose.FrPost.FrMainBlockJ
import ConLecheX86.Compose.Bridge.FrPreSplit12J
import ConLecheX86.Compose.RoSplit249
import ConLecheX86.Prove.F9.RoChunks113
import ConLecheX86.Prove.F10.HoistPX
import ConLecheX86.Prove.F10.BiInit.RoKeep249
import ConLecheX86.Compose.Bridge.FrAccBiRo
import ConLecheX86.Prove.F9.FrPreLitFlags
import ConLecheX86.Compose.Bridge.FrPreGhost
import ConLecheX86.Prove.View.HSlots
import ConLecheX86.Compose.Supply.PartFlags
import ConLecheX86.Compose.ValueFamilyM

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model.Layout (W_STACK_LO W_STACK_HI_SM)
open ConLecheX86.Check (Code CallArgs SliceOk bytesOf textImage)
open ConLecheX86.Prove.F9.Top (TopModel FrontOut)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK RO3 GrantAcc)
open ConLecheX86.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is)
open ConLecheX86.Prove.F0.Layout (at')
open ConLecheX86.Prove.F10.BiInit (BiTabs RoCells)
open ConLecheX86.Prove.F10.Hoist (depsA depsBytes)
open ConLecheX86.Prove.F10.HoistC16 (hoistV)
open ConLecheX86.Prove.F1.PgView (lineFc)
open ConLecheX86.Prove.F10.FrMainC16 (Args frMainC)
open ConLecheX86.Compose.Bridge (withArea meets_area)
open ConLecheX86.Compose.FrPost.FrMainBlockJ (sigC sigC_meets)
open ConLecheX86.Compose.ValueM (MapAt mapAtOf)

namespace ConLecheX86.Compose.FrPost.FrMainBlockJ5M

variable [XHost]

/-! ## The ghost and the contract family over `MapAt` -/

omit [XHost] in
/-- `sigC`'s pre at a pair, unfolded one step (so that the member's pre is compared with the member's, not with
`sigC`'s through the ghost's fields). -/
theorem sigC_pre_mk {I : Type} {A : I → Type} (c : ∀ n, Contract (A n)) (n : I) (x : A n) (t : MachineData) :
    (sigC c).pre ⟨n, x⟩ t = (c n).pre x t :=
  rfl

/-! ## The block -/

end ConLecheX86.Compose.FrPost.FrMainBlockJ5M

/-! ## The axioms of what this file adds -/
