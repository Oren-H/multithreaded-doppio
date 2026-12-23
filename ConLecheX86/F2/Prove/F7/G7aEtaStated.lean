import ConLecheX86.F2.Prove.F7.StructEtaFullTop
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

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.G7aEtaStated
open_if_ns ConLecheX86.Prove

variable [XHost]

variable (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **`struct_eta_full` meets `structEtaFullC (KView.withEnv W) K n`**: `StructEtaFull.struct_eta_full_meets_code`. -/
theorem struct_eta_full_meets {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.StructEtaFull.code k) (n : Nat)
    (hK : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (hSL : F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hSF : F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hEF : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hET : F2.Prove.Env.envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table"))
    (hEq : (ConLecheX86.F2.Prove.Lvl.Equiv.equivListK (ConLecheX86.F2.Prove.F7.KView.withEnv W) n).Meets 0
      (Kraken.Labels.label! "lvl_equiv_list"))
    (hL : (F2.Prove.F7.Arm.listC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "defeq_list"))
    (nd : Nat) (hnd : nd ≤ 65536)
    (hP : (mkProjK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "st_mk_proj")) :
    (structEtaFullC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "struct_eta_full") :=
  StructEtaFull.struct_eta_full_meets_code W K hk n hK hSL hSF hEF hET hEq hL nd hnd hP

end ConLecheX86.F2.Prove.F7.G7aEtaStated
