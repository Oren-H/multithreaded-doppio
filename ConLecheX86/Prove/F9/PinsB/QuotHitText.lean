import ConLecheX86.Prove.F9.PinsB.QuotHit
import ConLecheX86Text.F9A2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.Model.Builtin (cBIH rdS)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of any_frame any_absorb wpS_open1)
open ConLecheX86.Prove.F1.Decl (quotCode u32At lpsWords LpsAt)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.Prove.F9.PinsB.QuotHit

theorem code_eq_text : code = ConLecheX86.Text.F9A2.fn.quot_pin_hit := by rfl

end ConLecheX86.Prove.F9.PinsB.QuotHit
