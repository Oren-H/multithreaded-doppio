import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F11.DabsTa152
import ConLecheX86.F2.Prove.F11.Code.IbTargetAbsText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Heap.Lend X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ConLecheX86.F2.Prove.F11.TargetAbs

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.TargetAbs

namespace Ta152

open ConLecheX86.F2.Prove.F11.Code.IbTargetAbs
open_if_ns ConLecheX86.F2.Prove.F11
variable [XHost]

open ConLecheX86.F2.Prove.Walk.Whole (MeetsW Again leafCode)

theorem ib_target_abs_door_of_go {k kl : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.ib_target_abs k) (hleaf : XInfixAt leafCode kl) (V : Tables2) (dm : Nat)
    (hclr : ConLecheX86.F2.Prove.Walk.Wn.Key.bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear"))
    (hgo : MeetsW (goC V dm) Go152.AbsFull 0 (Kraken.Labels.label! "ib_target_abs_go")) :
    MeetsW (taC V dm) (Again (taC V dm) 0 Later (Kraken.Labels.label! "ib_target_abs_b")) 0 (Kraken.Labels.label! "ib_target_abs__door") :=
  ta_door_code (code_eq_text ▸ hk) hleaf hclr hgo

end Ta152

end ConLecheX86.F2.Prove.F11.TargetAbs
