import ConLecheX86.F2.Prove.Lvl.SubstMBase
import ConLecheX86Text.Version29

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F5c
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2 cacheWords2)
open ConLecheX86.F2.Prove.F5c (SubstArgs lvlSubstC)

namespace ConLecheX86.F2.Prove.Lvl.SubstM

/-- The blocks above are the reader's reading of the text's file. -/
theorem code_eq_text : code = ConLecheX86.Text.Version29.fn.lvl_subst_m := by rfl

end ConLecheX86.F2.Prove.Lvl.SubstM
