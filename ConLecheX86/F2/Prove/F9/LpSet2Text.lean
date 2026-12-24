import ConLecheX86.F2.Prove.F9.LpSet2
import ConLecheX86.F2.Prove.F9.LpCode2Text

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F9.Lp (andA LpKind allA stepA LpSpec PsOK names lpKind LpP)

namespace ConLecheX86.F2.Prove.F9.Lp

variable [XHost]

theorem lp_go_set_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.all_lparams_defined k)
    (ans : Handle → Option Bool) (Q : LArgs → Prop)
    (ht1 : (t1Q ans Q).Meets 0 (Kraken.Labels.label! "lp_go__t1"))
    (hc3 : (c3Q ans Q).Meets 0 (Kraken.Labels.label! "lp_go__c3")) :
    (lpGoSetQ ans Q).Meets 0 (Kraken.Labels.label! "lp_go_set") :=
  lp_go_set_meets_code (XInfixAt.append_right (by rw [← ConLecheX86.F2.Prove.F9.LpCode.codeWalk_eq, ← List.append_assoc]; exact XInfixAt.append_left (ConLecheX86.F2.Prove.F9.LpCode.code_eq_text ▸ hk))) ans Q ht1 hc3

end ConLecheX86.F2.Prove.F9.Lp
