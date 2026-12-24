import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86Text.F2
import ConLecheX86Text.Version37

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F10.Mk0

variable [XHost]

omit [XHost] in
theorem nanon_eq_text : nanonCode = ConLecheX86.Text.F2.fn.st_mk_nanon := by rfl

omit [XHost] in
theorem lzero_eq_text : lzeroCode = ConLecheX86.Text.Version37.fn.st_mk_lzero := by rfl

theorem st_mk_nanon_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.st_mk_nanon k)
    (hgf : ConLecheX86.F2.Prove.Store.GenFix.genFixC.Meets 0 (Kraken.Labels.label! "st_gen_fix")) :
    mkNAnonC.Meets 0 (Kraken.Labels.label! "st_mk_nanon") :=
  nanon_meets_code (nanon_eq_text ▸ hk) hgf

theorem st_mk_lzero_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lzero k)
    (hgf : ConLecheX86.F2.Prove.Store.GenFix0.genFix0C.Meets 0 (Kraken.Labels.label! "st_gen_fix0")) :
    mkLZeroC.Meets 0 (Kraken.Labels.label! "st_mk_lzero") :=
  lzero_meets_code (lzero_eq_text ▸ hk) hgf

end ConLecheX86.F2.Prove.F10.Mk0
