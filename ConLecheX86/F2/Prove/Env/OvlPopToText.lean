import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.Env.OvlPopTo
import ConLecheX86.F2.Prove.Env.OvlEndsText
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Env.PopTo

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env

theorem code_eq_text : code = ConLecheX86.Text.Version30.fn.ovl_pop_to := by rfl

end ConLecheX86.F2.Prove.Env.PopTo

namespace ConLecheX86.F2.Prove.Env

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Env

theorem ovl_pop_to_meets [XHost] {k ke : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.ovl_pop_to k) (he : XInfixAt ConLecheX86.Text.Version30.fn.x2_ends ke) :
    ovlPopToC.Meets 0 (Kraken.Labels.label! "ovl_pop_to") :=
  PopTo.ovlPopTo_meets_code (PopTo.code_eq_text ▸ hk) (Ends.pop_end_meets he)

end ConLecheX86.F2.Prove.Env
