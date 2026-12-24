import ConLecheX86.F2.Prove.Kept.TypePutJProbe
import ConLecheX86Text.Version29

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open ConLecheX86.F2.Prove.Kept.TypeBit

namespace ConLecheX86.F2.Prove.Kept.TypePutJ

theorem code_eq_text : code = ConLecheX86.Text.Version29.fn.kr_type_put := by rfl

end ConLecheX86.F2.Prove.Kept.TypePutJ
