import ConLecheX86.F2.Prove.Store.MkConstFix2
import ConLecheX86Text.Version26

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.GenMk

open_if_ns ConLecheX86.Prove.Store.GenMk ConLecheX86.Prove.Store ConLecheX86.Prove ConLecheX86.Prove.Store.GenFix
open ConLecheX86.F2.Prove.Store.GenFix0 (slotAt0 ArgsOK FixRegs0 genFix0RC fix_exh fix_ret hdl_zero_iff w0_lo w0_hi)
set_option linter.unusedSectionVars false
variable [XHost]

omit [XHost] in
theorem csCode_eq_text : csCode = ConLecheX86.Text.Version26.fn.st_mk_const := by rfl

end ConLecheX86.F2.Prove.Store.GenMk
