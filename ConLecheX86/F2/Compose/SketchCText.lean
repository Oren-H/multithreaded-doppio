import ConLecheX86.F2.Compose.SketchC
import ConLecheX86.F2.Entries.JunctionAreas
import ConLecheX86.F2.Again.Exits
import ConLecheX86.F2.Compose.TblF2

open Kraken.X64

open X86WP X86WP.Mech X86WP.Heap SepProp
open ConLecheX86.Check
open ConLecheX86.Check.V2 (InBlock)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Entries
open ConLecheX86.F2.Entries.BridgeProof
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK GrantAcc)
open ConLecheX86.Prove.F9.Top
open ConLecheX86.F2.Compose.B (C R RO2 tail_placed goalParse_mono htbl_f2 htrd_f2 htbl2_of_htbl)

namespace ConLecheX86.F2.Compose.C

def ParseWalkF2 : Prop :=
  ∀ [XHost] [HostOf C R] [ConLecheX86.F2.Flush.Tiers.SecondRun] {k : Nat}, XInfixAt ConLecheX86.F2.Entries.tail k → ∀ (k0 k1 : Nat),
    Code C k0 → Code R k1 → ∀ P : PartsF2 C R k0 k1, ConLecheX86.F2.Again.ExitsAt →
    GoalParse C R k0 k1 (fun a => SupportedIn (RegionCell C R k0 k1 a) (JA P a))

/-- The junction with the zero areas and the copy's place: `JOfPartsA` of the supplier's parts. -/
def JAC (S : ∀ (k0 k1 : Nat) [XHost] [HostOf C R] [ConLecheX86.F2.Flush.Tiers.SecondRun], Code C k0 → Code R k1 → PartsF2 C R k0 k1) (k0 k1 : Nat) :
    ∀ [XHost], CallArgs → SepProp :=
  letI := ConLecheX86.F2.Flush.Tiers.firstRun; JOfPartsA (fun hc hr => S k0 k1 hc hr)

end ConLecheX86.F2.Compose.C
