import ConLecheX86.F2.Prove.F9.PinsB.LitShapeCode
import ConLecheX86Text.Version26

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_cons)
open ConLecheX86.Prove.F11 (LpsRO)

namespace ConLecheX86.F2.Prove.F9.PinsB.LitShape

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsB

theorem code_eq_text : code = ConLecheX86.Text.Version26.fn.lit_shape_ok := by rfl

end ConLecheX86.F2.Prove.F9.PinsB.LitShape
