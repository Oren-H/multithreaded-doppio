import ConLecheX86Text.Version26
import ConLecheX86.Hand.Prove.F1.PsHex
import ConLecheX86.F2.Prove.F1.PaByteValCode
import ConLecheX86.F2.Prove.F10.PartTwinC
import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.Store.GenMkByteLit2

open Kraken.X64

open X86WP X86WP.Mech
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F1.ReaderTexts

theorem st_mk_bytelit_eq_text :
    ConLecheX86.F2.Prove.Store.GenMkByteLit.code = ConLecheX86.Text.Version26.fn.st_mk_bytelit := by rfl

variable [XHost]

/-- **`st_mk_bytelit` meets its contract**, given `st_gen_fix`'s. -/
theorem st_mk_bytelit_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_bytelit k)
    (hgf : ConLecheX86.F2.Prove.Store.GenFix.genFixC.Meets 0 (Kraken.Labels.label! "st_gen_fix")) :
    ConLecheX86.F2.Prove.Store.MkByteLit.mkByteLitC.Meets 0 (Kraken.Labels.label! "st_mk_bytelit") :=
  ConLecheX86.F2.Prove.Store.GenMkByteLit.byteLit_meets_code (st_mk_bytelit_eq_text ▸ hk) hgf

end ConLecheX86.F2.Prove.F1.ReaderTexts
