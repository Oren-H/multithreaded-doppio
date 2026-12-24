import ConLecheX86Text.Version29
import ConLecheX86.F2.Cap16.DrvFoldFR

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F9.Decl (Iface stepC)
open ConLecheX86.Prove.F9.Decl.Cap16Fold (foldFC)
open ConLecheX86.Prove.F9.Flush (FlushI)
open ConLecheX86.F2.Prove.F9.FlushR (flushCR MemoSplit StartStep)

namespace ConLecheX86.F2.Cap16.DrvFoldR

/-- The code blocks are the reading of the text's `fn.drv_fold`. -/
theorem codeR_eq_text : codeR = ConLecheX86.Text.Version29.fn.drv_fold := by rfl

variable [XHost] (I : Iface) (L : FlushI I)

end ConLecheX86.F2.Cap16.DrvFoldR
