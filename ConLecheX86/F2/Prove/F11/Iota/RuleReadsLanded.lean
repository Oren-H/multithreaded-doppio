import ConLecheX86.F2.Prove.F11.Iota.RuleReadsMeets
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.RuleReadsForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7 ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F11.Iota.RuleReads
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

variable [XHost] (T : TierI) (L : F2.Prove.F11.Leaf.EnvLink T.V)

theorem ib_rule_reads_meets_landed {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_rule_reads k) (nd : Nat)
    (hpo : (iotaPartsOfC T nd).Meets 0 (Kraken.Labels.label! "ib_iota_parts_of"))
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hpa : (iotaPartsAtL T L nd).Meets 0 (Kraken.Labels.label! "ib_iota_parts_at"))
    (hpr : (iotaPartsRelC T L nd).Meets 0 (Kraken.Labels.label! "ib_iota_parts_rel")) :
    (ruleReadsC T L (160 + nd)).Meets 0 (Kraken.Labels.label! "ib_rule_reads") :=
  ib_rule_reads_meets T L hk (160 + nd) nd (Nat.le_refl _) hpo hef hpa hpr

end ConLecheX86.F2.Prove.F11.Iota.RuleReads
