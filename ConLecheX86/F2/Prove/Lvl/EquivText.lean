import ConLecheX86.F2.Prove.Lvl.Equiv
import ConLecheX86Text.Version26

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Lvl.LvlC hiding LsRel lput LGrow LKeep LArgs LCells LPost lvC
open ConLecheX86.Prove.Lvl.EquivN
open ConLecheX86.F2.Prove.Lvl.LvlC ConLecheX86.F2.Prove.Lvl.EquivN ConLecheX86.F2.Prove.Lvl.EquivRun
set_option linter.unusedSimpArgs false

namespace ConLecheX86.F2.Prove.Lvl.Equiv

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Lvl

theorem eqv_code_eq_text : eqvCode = ConLecheX86.Text.Version26.fn.lvl_equiv := by rfl

end ConLecheX86.F2.Prove.Lvl.Equiv
