import ConLecheX86.F2.Prove.F11.G4.P7RulesOkEntry
import ConLecheX86.F2.Prove.F11.G4.P7RulesOkLoop
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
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
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.G4.P7CodeText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4
open_if_ns ConLecheX86.Prove.F11.G4.P7
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P7
open ConLecheX86.F2.Prove.F11.G4.P7.Code (code code_eq_text)

namespace ConLecheX86.F2.Prove.F11.G4.P7.RulesOk
open_if_ns ConLecheX86.Prove.F11.G4.P7.RulesOk
open_if_ns ConLecheX86.Prove

variable [XHost] (T : TierI)

/-- **The code meets `rulesOkC T mode nd`, given both regions.** -/
theorem rulesOk_meets_of_regions (mode : ConLeche.CheckMode) (nd : Nat)
    (hentry : ∀ (a : IArgs T ConLecheX86.Prove.F11.G4.P7.RkA) (R : SepProp) (ra : Int64) (t : MachineData),
      (cuts T mode nd a R ra t).Region ((rulesOkC T mode nd).Outcome 0 a R ra t) .entry)
    (hloop : ∀ (a : IArgs T ConLecheX86.Prove.F11.G4.P7.RkA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GL T),
      (cuts T mode nd a R ra t).Region ((rulesOkC T mode nd).Outcome 0 a R ra t) (.loop g)) :
    (rulesOkC T mode nd).Meets 0 (Kraken.Labels.label! "ib_class_rules_ok") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T mode nd x R ra t).runs_label (fun
      | .entry => hentry x R ra t
      | .loop g => hloop x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

theorem ib_class_rules_ok_meets_of_regions {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_rules_ok k)
    (mode : ConLeche.CheckMode) (nd : Nat)
    (hentry : XInfixAt code k → ∀ (a : IArgs T ConLecheX86.Prove.F11.G4.P7.RkA) (R : SepProp) (ra : Int64) (t : MachineData),
      (cuts T mode nd a R ra t).Region ((rulesOkC T mode nd).Outcome 0 a R ra t) .entry)
    (hloop : XInfixAt code k → ∀ (a : IArgs T ConLecheX86.Prove.F11.G4.P7.RkA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GL T),
      (cuts T mode nd a R ra t).Region ((rulesOkC T mode nd).Outcome 0 a R ra t) (.loop g)) :
    (rulesOkC T mode nd).Meets 0 (Kraken.Labels.label! "ib_class_rules_ok") :=
  rulesOk_meets_of_regions T mode nd (hentry (code_eq_text ▸ hk)) (hloop (code_eq_text ▸ hk))

theorem ib_class_rules_ok_meets_both {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_rules_ok k)
    (mode : ConLeche.CheckMode) (nd : Nat)
    (hAl : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hO : (rulesOfC T mode nd).Meets 0 (Kraken.Labels.label! "ib_class_rules_of")) :
    (rulesOkC T mode nd).Meets 0 (Kraken.Labels.label! "ib_class_rules_ok") :=
  ib_class_rules_ok_meets_of_regions T hk mode nd
    (fun hk' a R ra t => r_entry T hk' mode nd hAl a R ra t)
    (fun hk' a R ra t g => r_loop T hk' mode nd hO a R ra t g)

end ConLecheX86.F2.Prove.F11.G4.P7.RulesOk
