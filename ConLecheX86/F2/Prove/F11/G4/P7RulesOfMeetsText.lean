import ConLecheX86.F2.Prove.F11.G4.P7RulesOfMeets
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

namespace ConLecheX86.F2.Prove.F11.G4.P7.RulesOf

open_if_ns ConLecheX86.Prove.F11.G4.P7.RulesOf
open_if_ns ConLecheX86.Prove
variable [XHost] (T : TierI)

theorem ib_class_rules_of_meets_of_loop {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_rules_ok k)
    (mode : ConLeche.CheckMode) (nd : Nat)
    (hAl : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hloop : ∀ (a : IArgs T RoA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GL T),
      (cuts T mode nd a R ra t).Region ((rulesOfC T mode nd).Outcome 0 a R ra t) (.loop g)) :
    (rulesOfC T mode nd).Meets 0 (Kraken.Labels.label! "ib_class_rules_of") :=
  rulesOf_meets_of_loop T (code_eq_text ▸ hk) mode nd hAl hloop

end ConLecheX86.F2.Prove.F11.G4.P7.RulesOf
