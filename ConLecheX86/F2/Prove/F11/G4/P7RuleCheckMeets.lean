import ConLecheX86.F2.Prove.F11.G4.P7RcFvWIP
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G2.IdxSorts
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P7Code
import ConLecheX86.F2.Prove.F11.G4.P7RcModel
import ConLecheX86.F2.Prove.F11.G4.P7Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamClosed
import ConLecheX86.F2.Prove.F11.StreamClosedCode
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F7.MajorIsProof
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P7
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P7
open ConLecheX86.F2.Prove.F11.G4.P7.Code (code code_eq_text)

namespace ConLecheX86.F2.Prove.F11.G4.P7.RuleCheck
open_if_ns ConLecheX86.Prove

variable [XHost] (T : TierI)

theorem rc_meets_code {k : Nat} (hk : XInfixAt code k) (mode : ConLeche.CheckMode) (nd : Nat)
    (hH : (hasLooseBVarInK T nd).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hA : (allLPK T nd).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hC : (constsResolveK T nd).Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hI : (inferC T.V T.K fuelTop).Meets 0 (Kraken.Labels.label! "infer"))
    (hS : (ConLecheX86.F2.Prove.F11.G4.stripLamsIC T nd).Meets 0 (Kraken.Labels.label! "ib_strip_lams"))
    (hM : (ConLecheX86.F2.Prove.F11.G4.mentionsAnyIC T nd).Meets 0 (Kraken.Labels.label! "ib_mentions_any"))
    (hMH : (mentionsAnyHIC T nd).Meets 0 (Kraken.Labels.label! "ib_mentions_any")) :
    (rcC T mode nd).Meets 0 (Kraken.Labels.label! "ib_class_rule_check") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T mode nd x R ra t).runs_label
    (fun
      | .entry => r_entry T hk mode nd hH x R ra t
      | .fv g => r_fv T hk mode nd hA hC hI hS x R ra t g
      | .dloop g => r_dloop T hk mode nd hC hM x R ra t g
      | .unres g => r_unres T hk mode nd hMH x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- **`ib_class_rule_check` meets `rcC` (THE RESULT).** The code the reader reads from the pinned text
`ib_class_rules_ok.s`, placed anywhere in any host program, meets `rcC T mode nd` whenever its
seven callees meet their contracts: the call returns with `classRuleCheck mode fe pushed cvR n gen` run from the
model state the bytes stand for, or ends at a give-up. -/
theorem ib_class_rule_check_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_rules_ok k)
    (mode : ConLeche.CheckMode) (nd : Nat)
    (hH : (hasLooseBVarInK T nd).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hA : (allLPK T nd).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hC : (constsResolveK T nd).Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hI : (inferC T.V T.K fuelTop).Meets 0 (Kraken.Labels.label! "infer"))
    (hS : (ConLecheX86.F2.Prove.F11.G4.stripLamsIC T nd).Meets 0 (Kraken.Labels.label! "ib_strip_lams"))
    (hM : (ConLecheX86.F2.Prove.F11.G4.mentionsAnyIC T nd).Meets 0 (Kraken.Labels.label! "ib_mentions_any"))
    (hMH : (mentionsAnyHIC T nd).Meets 0 (Kraken.Labels.label! "ib_mentions_any")) :
    (rcC T mode nd).Meets 0 (Kraken.Labels.label! "ib_class_rule_check") :=
  rc_meets_code T (code_eq_text ▸ hk) mode nd hH hA hC hI hS hM hMH

end ConLecheX86.F2.Prove.F11.G4.P7.RuleCheck
