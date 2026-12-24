import ConLecheX86.F2.Prove.F7.InstSpine
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.IotaB.ISpine

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.IotaB

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.inst_spine := by rfl

variable (V : KView) [XHost]

theorem inst_spine_meets (hpol : Mdl.InstRevPolicyF2) {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.inst_spine k)
    {ndr nd1 nd : Nat}
    (hr : ndr ≤ nd) (h1 : nd1 + 48 ≤ nd)
    (hir : (instRevRangeK V ndr).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    (hi1 : (inst1K V nd1).Meets 0 (Kraken.Labels.label! "inst1_m")) :
    (instSpineK V nd).Meets 0 (Kraken.Labels.label! "inst_spine") :=
  inst_spine_meets_code V hpol (code_eq_text ▸ hk) hr h1 hir hi1

end ConLecheX86.F2.Prove.F7.IotaB.ISpine
