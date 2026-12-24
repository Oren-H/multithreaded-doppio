import ConLecheX86.F2.Prove.F9.ClFixed
import ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5
import ConLecheX86.F2.Compose.Values.FrRoomM
import ConLecheX86.F2.Compose.Values.RoCellsC3
import ConLecheX86.F2.Compose.ValuePrelude
import ConLecheX86.Hand.Own.PinText
import ConLecheX86.Compose.ValuePrelude
import ConLecheX86.Compose.RoSplit249
import ConLecheX86.F2.Compose.Bridge.FrAccBiRo
import ConLecheX86.Prove.F9.ClFixed
import ConLecheX86.F2.Tables.FrPre
import ConLecheX86.F2.Compose.Bridge.FrPreHcellsRo

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.F2.Model.Layout (W_STACK_LO W_STACK_HI_SM)
open ConLecheX86.Check (Code CallArgs SliceOk bytesOf textImage)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK RO3 GrantAcc)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf)
open ConLecheX86.Prove.F10.BiInit (RoCells)
open ConLecheX86.Prove.F10.Hoist (depsA depsBytes)
open ConLecheX86.F2.Prove.F9.ClCheck.Fix (RoFix)

namespace ConLecheX86.F2.Compose.FrPost.FrMainPremJ5

variable [XHost] {code : Program} {k0 k1 : Nat}

omit [XHost] in
theorem h2_sm {D : Nat} (hD : D + 16 ≤ W_STACK_HI_SM - 8 - W_STACK_LO - ConLecheX86.Hand.Prove.F0.MasksLayout.RD_LOW) :
    ∀ a, ElOK a → D + 16 ≤ (mapOf a).stackHi - 8 - W_STACK_LO - ConLecheX86.Hand.Prove.F0.MasksLayout.RD_LOW :=
  ConLecheX86.F2.Compose.ValuesM.room_of_small hD

end ConLecheX86.F2.Compose.FrPost.FrMainPremJ5

/-! ## The axioms of what this file adds -/
