import ConLecheX86.F2.Prove.F9.PinsC.NatShapeBase
import ConLecheX86Text.F2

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

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.nat_shape := by rfl

end ConLecheX86.F2.Prove.F9.PinsC.NatShape
