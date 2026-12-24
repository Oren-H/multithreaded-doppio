import ConLecheX86.F2.Prove.F11.StreamRecsCheck
import ConLecheX86.Prove.F11.StreamRecsCheckCodeText
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.StreamRecsCheck

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.StreamRecsCheckCode (code code_eq_text)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
variable [XHost] (T : TierI) (FR : Store → RO → BitVec 64 → TargetMajor → Nat → Prop)

omit [XHost] in
set_option maxRecDepth 1000000 in
theorem code_f2 :
    ConLecheX86.Text.F2.fn.ib_stream_recs_check = ConLecheX86.Text.F11Stream1.fn.ib_stream_recs_check := rfl

end ConLecheX86.F2.Prove.F11.StreamRecsCheck
