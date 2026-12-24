import ConLecheX86.Compose.Bridge.RfvK
import ConLecheX86.Prove.F11.RappPolicy
import ConLecheX86.F2.Compose.Bridge.RfvK
import ConLecheX86.F2.Prove.F11.RappTwo
import ConLecheX86.F2.Prove.F11.RappPolicy
import ConLecheX86.F2.Prove.F11.RappRStep
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.F7 ConLecheX86.Prove.View ConLecheX86.Prove.Kept ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View ConLecheX86.F2.Prove.Kept
  ConLecheX86.F2.Prove.Walk
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.Prove.F11.Replace
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace
open ConLecheX86.Compose.Bridge (withArea meets_area)
open ConLecheX86.F2.Compose.Bridge (freshT wTg dwT FreshFrom storeStep_of_fresh)
open ConLecheX86.F2.Compose.Bridge.RfvK

namespace ConLecheX86.F2.Compose.Bridge.RappK

variable [XHost]

/-- The native's contract at an index, with the stack area. -/
abbrev natC (dm : Nat) (i : Ix) : Contract (ConLecheX86.F2.Prove.F11.Rapp.PTB (rfvV i.1 i.2.1) × BitVec 64) :=
  withArea (ConLecheX86.F2.Prove.F11.Rapp.rappBothC (rfvV i.1 i.2.1) dm i.2.2) (i.2.2 + 96)

theorem natU_meets {dm : Nat}
    (h : ∀ (vi0 : StoreTImg) (st0 : Store) (dd : Nat),
      (ConLecheX86.F2.Prove.F11.Rapp.rappBothC (rfvV vi0 st0) dm dd).Meets (dd + 96)
        (Kraken.Labels.label! "ib_replace_apps")) :
    (uC (natC dm)).Meets 0 (Kraken.Labels.label! "ib_replace_apps") :=
  uC_meets fun i => meets_area (h i.1 i.2.1 i.2.2)

section Knot

variable {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)

end Knot

end ConLecheX86.F2.Compose.Bridge.RappK
