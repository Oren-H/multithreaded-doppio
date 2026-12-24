import ConLecheX86.F2.Prove.F9.CapFlushR
import ConLecheX86Text.Version29

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd)
open ConLecheX86.Prove.F9.Decl (Iface Cells StackCells AccD DeclShape room stack_split grant_pad_call
  giveUpAt_of wpS_open1 cells_post)

namespace ConLecheX86.F2.Prove.F9.FlushR.Code

open ConLecheX86.Prove.F9.Flush
open ConLecheX86.F2.Prove.F9.FlushR (BndClearR flushCR)
open ConLecheX86.Prove.F9.Flush.Code (frame16 le_of_ult_false)

/-- The code block is the reading of the text's `fn.cap_flush`. -/
theorem code_eq_text : code = ConLecheX86.Text.Version29.fn.cap_flush := by rfl

variable [XHost] (I : Iface) (F : FlushI I)

/-- **`cap_flush` meets `flushCR I F`**, on the text's `fn.cap_flush` at any placement `k`. -/
theorem capFlush_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.cap_flush k) (Q : Parts I F)
    (hc : Callees I F Q) : (flushCR I F).Meets 0 (Kraken.Labels.label! "cap_flush") :=
  capFlush_meets_code I F (code_eq_text ▸ hk) Q hc

end ConLecheX86.F2.Prove.F9.FlushR.Code
