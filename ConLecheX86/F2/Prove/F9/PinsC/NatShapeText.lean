import ConLecheX86.F2.Prove.F9.PinsC.NatShape
import ConLecheX86.F2.Prove.F9.PinsC.NatShapeBaseText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (stack_split frame32 wpS_open1 giveUpAt_of)

namespace ConLecheX86.F2.Prove.F9.PinsC.NatShape

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC
open_if_ns ConLecheX86.F2.Prove.F9.PinsC
variable [XHost]

theorem nat_shape_meets_f2 (T : Tables2) {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_shape k)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")) :
    (ConLecheX86.F2.Prove.F9.PinsC.natShapeC T).Meets 0 (Kraken.Labels.label! "nat_shape") :=
  natShape_meets_code (code_eq_text ▸ hk) T hef

end ConLecheX86.F2.Prove.F9.PinsC.NatShape
