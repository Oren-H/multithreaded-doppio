import ConLecheX86.F2.Prove.F11.DmatchTcm
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.Dmatch.Tcm

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dmatch
open X86WP (XHost XInfixAt)
open_if_ns ConLecheX86.F2.Prove.F11

theorem code_eq_textF2 :
    ConLecheX86.Prove.F11.Code.IbTargetClassMatch.code = ConLecheX86.Text.F2.fn.ib_target_class_match := by rfl

end ConLecheX86.F2.Prove.F11.Dmatch.Tcm
