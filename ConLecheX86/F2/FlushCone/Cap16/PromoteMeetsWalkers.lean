import ConLecheX86.F2.FlushCone.Cap16.PromoteMeetsWhole
import ConLecheX86.F2.FlushCone.Cap16.PromoteField
import ConLecheX86.F2.FlushCone.Cap16.PromoteList
import ConLecheX86.F2.FlushCone.Cap16.FireMeets
import ConLecheX86.F2.FlushCone.Cap16.RulesMeets
import ConLecheX86.F2.FlushCone.Cap16.PromoteProj
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Cap16.Top.Meets110
open_if_ns ConLecheX86.Prove.Cap16.Top.Meets110

open ConLecheX86.F2.Prove.Cap16 ConLecheX86.F2.Prove.Cap16.Top

variable [XHost]

/-- **The five walkers**, at the five functions' placements in Code2's `Code`. -/
theorem walkers_built (V : Tables2) {kf kl kfi kr kp : Nat}
    (hkf : XInfixAt Code.code_cap_promote_field kf) (hkl : XInfixAt Code.code_cap_promote_list kl)
    (hkfi : XInfixAt Code.code_cap_promote_fire kfi) (hkr : XInfixAt Code.code_cap_promote_rules kr)
    (hkp : XInfixAt Code.code_cap_promote_proj kp) : Walkers V where
  field hgo := ConLecheX86.F2.Prove.Cap16.Field.fieldMeets V (ConLecheX86.F2.Prove.Cap16.Field.code_eq ▸ hkf) hgo
  list hgo := ConLecheX86.F2.Prove.Cap16.List74.list_meets_code hkl hgo
  fire hkid := ConLecheX86.F2.Prove.Cap16.FireProof.capPromoteFire_meets hkfi hkid
  rules hkid hfire := ConLecheX86.F2.Prove.Cap16.RulesProof.capPromoteRules_meets_f2 hkr hkid hfire
  proj hkid := ConLecheX86.F2.Prove.Cap16.Proj.capPromoteProj_meets_code hkp hkid

end ConLecheX86.F2.Prove.Cap16.Top.Meets110
