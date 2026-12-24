import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.Env.OvlPush
import ConLecheX86.F2.Prove.Env.OvlEndsText
import ConLecheX86Text.F2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Env.OvlPush

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
variable [XHost]

omit [XHost] in
theorem code_eq_text : code = ConLecheX86.Text.Version30.fn.ovl_push := by rfl

theorem ovl_push_meets {k ke : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.ovl_push k) (he : XInfixAt ConLecheX86.Text.Version30.fn.x2_ends ke) :
    ovlPushC.Meets 0 (Kraken.Labels.label! "ovl_push") :=
  ovlPush_meets_code (code_eq_text ▸ hk) (Ends.push_end_meets he)

end ConLecheX86.F2.Prove.Env.OvlPush
