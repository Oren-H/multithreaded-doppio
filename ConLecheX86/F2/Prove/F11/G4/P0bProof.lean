import ConLecheX86.F2.Prove.F11.G4.P0bGenMeets
import ConLecheX86.F2.Prove.F11.G4.P0bRCp2
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bAssembly
import ConLecheX86.F2.Prove.F11.G4.P0bCLDom
import ConLecheX86.F2.Prove.F11.G4.P0bCLEntry
import ConLecheX86.F2.Prove.F11.G4.P0bCLFacts
import ConLecheX86.F2.Prove.F11.G4.P0bCLLams150
import ConLecheX86.F2.Prove.F11.G4.P0bCLMeets150
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bCuts
import ConLecheX86.F2.Prove.F11.G4.P0bGFacts
import ConLecheX86.F2.Prove.F11.G4.P0bRofLend
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P6Model
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.G4.P0bCodeText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P0b
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4

open ConLecheX86.Prove.F11.G4.P0b
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4

variable [XHost] (T : TierI)

/-- **`ib_class_gen_rule` meets `genRuleC T nd`, given its region `cp2`** (the statement of
`P0bStated.ib_class_gen_rule_meets` with the hypothesis `hRcp2` added). -/
theorem ib_class_gen_rule_meets_of_cp2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_gen_rule k)
    (nd : Nat)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hop : (openPisIC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hpd : (ConLecheX86.F2.Prove.F11.G4T.ACallees.piDomsC T nd).Meets 0 (Kraken.Labels.label! "ib_target_pi_doms_with"))
    (hsv : (ConLecheX86.F2.Prove.F11.G4.P1.slotVarC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_slot_var"))
    (hih : (ConLecheX86.F2.Prove.F11.G4.P2.ihPartsIC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_ih_parts"))
    (han : (mkAppNK T nd).Meets 0 (Kraken.Labels.label! "mk_app_n"))
    (hct : (mkConstK T nd).Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (hap : (mkAppK T.V nd).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hbd : (ConLecheX86.F2.Prove.F11.G4.P1.bindC T).Meets 0 (Kraken.Labels.label! "ib_gen_binders"))
    (har : (absRangeK T nd).Meets 0 (Kraken.Labels.label! "abs_range"))
    (hlam : (mkLamK T.V nd).Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (hRcp2 : (closeLamsC T nd).Meets 0 (Kraken.Labels.label! "ib_close_lams") →
      ∀ (a : IArgs T GrA) (R : SepProp) (ra : Int64) (t : MachineData) (g : ConLecheX86.F2.Prove.F11.G4.P0bCuts.GG T),
      (ConLecheX86.F2.Prove.F11.G4.P0bCuts.gcuts T nd a R ra t).Region ((genRuleC T nd).Outcome 0 a R ra t) (.cp2 g)) :
    (genRuleC T nd).Meets 0 (Kraken.Labels.label! "ib_class_gen_rule") :=
  P0bGenMeets.gr_meets_cl T (ConLecheX86.F2.Prove.F11.G4.P0bCode.code_eq_text ▸ hk) nd hal hsv har hlam hop hpd hih han hct hap hbd hRcp2

/-- **`ib_class_gen_rule` meets `genRuleC T nd`** (the statement of `P0bStated.ib_class_gen_rule_meets`). -/
theorem ib_class_gen_rule_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_gen_rule k)
    (nd : Nat)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hop : (openPisIC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hpd : (ConLecheX86.F2.Prove.F11.G4T.ACallees.piDomsC T nd).Meets 0 (Kraken.Labels.label! "ib_target_pi_doms_with"))
    (hsv : (ConLecheX86.F2.Prove.F11.G4.P1.slotVarC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_slot_var"))
    (hih : (ConLecheX86.F2.Prove.F11.G4.P2.ihPartsIC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_ih_parts"))
    (han : (mkAppNK T nd).Meets 0 (Kraken.Labels.label! "mk_app_n"))
    (hct : (mkConstK T nd).Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (hap : (mkAppK T.V nd).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hbd : (ConLecheX86.F2.Prove.F11.G4.P1.bindC T).Meets 0 (Kraken.Labels.label! "ib_gen_binders"))
    (har : (absRangeK T nd).Meets 0 (Kraken.Labels.label! "abs_range"))
    (hlam : (mkLamK T.V nd).Meets 0 (Kraken.Labels.label! "st_mk_lam")) :
    (genRuleC T nd).Meets 0 (Kraken.Labels.label! "ib_class_gen_rule") :=
  ib_class_gen_rule_meets_of_cp2 T hk nd hal hop hpd hsv hih han hct hap hbd har hlam
    (fun hcl => P0bRCp2.gr_cp2_pf T (ConLecheX86.F2.Prove.F11.G4.P0bCode.code_eq_text ▸ hk) nd hcl)

end ConLecheX86.F2.Prove.F11.G4.P0b
