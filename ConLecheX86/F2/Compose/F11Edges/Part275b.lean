import ConLecheX86.Prove.F11.Blk.CrecMakeAny
import ConLecheX86.Prove.F11.Blk.CrecMakeAnyForms
import ConLecheX86.Prove.F11.Iota.Contracts
import ConLecheX86.Compose.TierF11
import ConLecheX86.Compose.Bridge.B18
import ConLecheX86.Prove.F11.Tbl.Contracts
import ConLecheX86.Prove.F11.Tbl.Code
import ConLecheX86.Prove.F5.ReadC
import ConLecheX86.Prove.F5.HasLooseBVarModel
import ConLecheX86.Prove.F7.Knot
import ConLecheX86.Prove.F11.Tbl.RecFireCuts
import ConLecheX86.Prove.F11.Tbl.RecFireLev
import ConLecheX86.Prove.F11.Tbl.CheckTables151
import ConLecheX86.Prove.F11.Tbl.SpbLemmas
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Compose.Bridge.B18
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeStated

open Kraken.X64

namespace ConLecheX86.F2.Compose.F11Edges.Part275b

open X86WP (XHost XInfixAt)

variable [XHost]

/-- **EDGE CLOSED: `ib_stream_rules_check` → `ib_rule_binds`**. -/
theorem edge_ib_stream_rules_check__ib_rule_binds (T : ConLecheX86.F2.Prove.F11.TierI) (nb ns : Nat)
    (hnb : 16 + ns ≤ nb)
    (hsl : (ConLecheX86.F2.Prove.F11.stripLamsBodyIC T ns).Meets 0
      (Kraken.Labels.label! "ib_strip_lams_body"))
    {k_rb : Nat} (h_rb : XInfixAt ConLecheX86.Text.F2.fn.ib_rule_binds k_rb) :
    (ConLecheX86.F2.Prove.F11.ruleBindsIC T nb).Meets 0 (Kraken.Labels.label! "ib_rule_binds") :=
  ConLecheX86.F2.Compose.Bridge.B18.ib_rule_binds_meetsI T h_rb nb ns hnb hsl

section CrecMake
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind

end CrecMake

end ConLecheX86.F2.Compose.F11Edges.Part275b
