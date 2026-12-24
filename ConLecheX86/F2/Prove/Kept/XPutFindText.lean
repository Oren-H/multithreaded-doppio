import ConLecheX86.F2.Prove.Kept.XPutFind
import ConLecheX86Text.Version29

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.XPut

open ConLecheX86.Prove.Kept
open ConLecheX86.F2.Prove.Kept.KrFarX

theorem code_eq_text : code = ConLecheX86.Text.Version29.fn.kr_x_put := by rfl

end ConLecheX86.F2.Prove.Kept.XPut
