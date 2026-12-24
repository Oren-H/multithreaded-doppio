import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.Prove.F11.View
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P1TmajAt
import ConLecheX86.F2.Prove.F11.G4.P1Binders
import ConLecheX86.F2.Prove.F11.G4.FireBase151
import ConLecheX86.F2.Prove.F11.G4.FireEntry151
import ConLecheX86.F2.Prove.F11.G4.FireLev151
import ConLecheX86.F2.Prove.F11.G4.FirePin151
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4.P3Nfs
import ConLecheX86.F2.Prove.F11.G4.P3SpecSF
import ConLecheX86.F2.Prove.F11.G4.PartFeR
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P7Spec
import ConLecheX86.F2.Prove.F11.G4.P7Stated
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.DreadCallees
import ConLecheX86.F2.Prove.F11.DreadSlotsProof
import ConLecheX86.F2.Prove.F11.PiDomsProof
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.F11.PiDomsProofText
import ConLecheX86.F2.Prove.F11.G4.P1TmajAtText
import ConLecheX86.F2.Prove.F11.G4.P1BindersText

open Kraken.X64

namespace ConLecheX86.F2.Compose.F11Edges.Alloc

open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind

variable [XHost]

theorem edge_ib_class_rules_of__ib_alloc
    (f_alloc : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_alloc k →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (T : ConLecheX86.F2.Prove.F11.TierI)
    {k k_al : Nat} (mode : ConLeche.CheckMode) (nd : Nat)
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_rules_ok k)
    (h_al : XInfixAt ConLecheX86.Text.F2.fn.ib_alloc k_al)
    (hP : (ConLecheX86.F2.Prove.F11.G4.paramLevelsIC T nd).Meets 0 (Kraken.Labels.label! "ib_param_levels"))
    (hG : (ConLecheX86.F2.Prove.F11.G4.P0b.genRuleC T nd).Meets 0
      (Kraken.Labels.label! "ib_class_gen_rule"))
    (hR : (ConLecheX86.F2.Prove.F11.G4.P7.rcC T mode nd).Meets 0
      (Kraken.Labels.label! "ib_class_rule_check")) :
    (ConLecheX86.F2.Prove.F11.G4.P7.rulesOfC T mode nd).Meets 0 (Kraken.Labels.label! "ib_class_rules_of") :=
  ConLecheX86.F2.Prove.F11.G4.P7.Stated.ib_class_rules_of_meets T hk mode nd (f_alloc h_al) hP hG hR

end ConLecheX86.F2.Compose.F11Edges.Alloc
