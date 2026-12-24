import ConLecheX86.F2.Compose.Bridge.B18
import ConLecheX86.Prove.F11.RuleBindsText
import ConLecheX86.F2.Tie
import ConLecheX86.Compose.CutTieC3

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Compose.Bridge.B18

open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge
open ConLecheX86.Prove.Lvl.Zeroness (split8 any_of)
open_if_ns ConLecheX86.Compose.Bridge.B18
variable [XHost] (T : ConLecheX86.F2.Prove.F11.TierI)

/-- **`ib_rule_binds` meets `ruleBindsIC T nd` (THE RESULT).** The code the reader reads from the pinned text of
`ib_rule_binds`, placed anywhere in any host program, meets `ruleBindsIC T nd` for every
tier view `T` and every stack need `nd` with `16 + ns ≤ nd`, whenever the code at `ib_strip_lams_body` meets
`stripLamsBodyIC T ns`: M4b's `ruleBinds rP r` returns `()` on the state the callee left (its image, fuel word and
room top), or the call ends at a give-up (`cl_reject` for the model's failure, or the callee's). -/
theorem ib_rule_binds_meetsI {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_rule_binds k)
    (nd ns : Nat) (hnd : 16 + ns ≤ nd)
    (hsl : (stripLamsBodyIC T ns).Meets 0 (Kraken.Labels.label! "ib_strip_lams_body")) :
    (ruleBindsIC T nd).Meets 0 (Kraken.Labels.label! "ib_rule_binds") :=
  rb_meets_codeI T (k := k) (by
    rw [RuleBinds.code_eq_text, ← ConLecheX86.Compose.CutTieC3.F11G4_1_ib_rule_binds_c3,
      ← ConLecheX86.F2.Tie.Checker5_ib_rule_binds_f2]
    exact hk) nd ns hnd hsl

end ConLecheX86.F2.Compose.Bridge.B18
