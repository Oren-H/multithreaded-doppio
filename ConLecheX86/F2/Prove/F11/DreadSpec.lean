import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.Prove.F11.DreadRecords
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.DreadSpec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s)

namespace ConLecheX86.F2.Prove.F11.Dread
open_if_ns ConLecheX86.Prove.F11.Dread
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread

open_if_ns ConLecheX86.F2.Prove.F11

variable (T : TierI)

/-! ## `ib_class_read_minor` -/

/-- **THE CONTRACT OF `ib_class_read_minor`** (stack `nd`): the model `classReadMinor nP motPos d dom` at the tier's
context, the SLOT at `r9` written on `some`. -/
def minorC [XHost] (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Dread.MinorArgs) :=
  ibWC T (ConLecheX86.Prove.F11.Dread.minorSig nd) (fun x => memRegion x.out 24)
    (fun x _ => @classReadMinorF2 RState T.I x.nP (ConLecheX86.Prove.F11.Dread.posOf x.ms) x.d x.dom)

/-! ## `ib_class_read_slots` -/

/-- **THE CONTRACT OF `ib_class_read_slots`** (stack `nd`): the model `classReadSlots p fe p.nP n [] p.nP e` at the
tier's context and the call's view `fe`. -/
def slotsC [XHost] (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Dread.SlotsArgs) :=
  ibC T (ConLecheX86.Prove.F11.Dread.slotsSig nd) (fun x fe => @classReadSlotsF2 RState T.I x.p fe x.p.nP x.n [] x.p.nP x.e)

/-! ## `ib_class_read` -/

/-- **THE CONTRACT OF `ib_class_read`** (stack `nd`): the model `classRead p fe p.nP p.recs` at the tier's context and
the call's view `fe`; the RD's first 24 bytes at `rsi` written on `some`; the room's base is not address 0. -/
def readC [XHost] (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Dread.ReadArgs) :=
  ibWC T (ConLecheX86.Prove.F11.Dread.readSig nd) (fun x => memRegion x.out 24)
    (fun x fe => @classReadF2 RState T.I x.p fe x.p.nP x.p.recs) (fun a => 0 < a.rb.toNat)

end ConLecheX86.F2.Prove.F11.Dread
