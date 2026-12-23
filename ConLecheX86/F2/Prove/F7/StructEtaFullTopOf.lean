import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.F7.StructEtaFullEntryB2P1
import ConLecheX86.F2.Prove.F7.StructEtaFullEntryB2P2
import ConLecheX86.F2.Prove.F7.StructEtaFullEntryB2P3
import ConLecheX86.F2.Prove.F7.StructEtaFullEntryB2P4
import ConLecheX86.F2.Prove.F7.StructEtaFullEntryB2X2s1
import ConLecheX86.F2.Prove.F7.StructEtaFullFront
import ConLecheX86.F2.Prove.F7.StructEtaFullBack
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.DefeqArms
import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aEtaCode
import ConLecheX86.F2.Prove.F7.G7aEtaSpec
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7.StructEtaFullCounts ConLecheX86.Prove.F7.StructEtaFullSuffix

namespace ConLecheX86.F2.Prove.F7.StructEtaFull
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.StructEtaFull

section TopOf
variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 100000000 in
/-- `StructEtaFullEntryB2.r_entry_pf` with the three tails as hypotheses. -/
theorem r_entry_pf_of (hT1 : r_entry_T1) (hT2 : r_entry_T2) (hT3 : r_entry_T3)
    {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.StructEtaFull.code k) (n : Nat)
    (hK : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (hSL : F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hEF : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hET : F2.Prove.Env.envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts W K n x R ra t).Region ((structEtaFullC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 x R ra t) .entry := by
  exact r_entry_p1 W K (r_entry_p2 (r_entry_x2s1) (r_entry_p3 (r_entry_p4 hT1 hT2 hT3))) hk n hK hSL hEF hET x R ra t

end TopOf

end ConLecheX86.F2.Prove.F7.StructEtaFull
