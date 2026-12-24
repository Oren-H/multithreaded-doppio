import ConLecheX86.F2.Prove.Kept.WcorePutProbe
import ConLecheX86Text.Version26

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept

namespace ConLecheX86.F2.Prove.Kept.WcorePut

theorem code_eq_text : code = ConLecheX86.Text.Version26.fn.kr_wcore_put := by rfl

end ConLecheX86.F2.Prove.Kept.WcorePut
