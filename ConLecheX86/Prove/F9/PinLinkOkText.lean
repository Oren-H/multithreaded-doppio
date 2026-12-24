import ConLecheX86.Prove.F9.PinLinkOk
import ConLecheX86Text.F9A2

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.F9.PinLinkOk

open ConLecheX86.Prove.F1.Decl (u32At LpsAt)

/-- The directives of the file `pin_list_ok.s` before `pin_link_ok` (the function `pin_list_ok`). -/
def textPre : Program := ConLecheX86.Text.F9A2.fn.pin_list_ok.take 221

/-- The directives of the file after `pin_link_ok` (the function `blk_member`). -/
def textPost : Program := ConLecheX86.Text.F9A2.fn.pin_list_ok.drop (221 + code.length)

set_option maxRecDepth 8192 in
/-- **The hand-written blocks are inside the reader's reading of the pinned text**: the reading is `textPre ++ code ++ textPost`. -/
theorem code_in_text : ConLecheX86.Text.F9A2.fn.pin_list_ok = textPre ++ (code ++ textPost) := by rfl

variable [XHost]

/-- The code sits in the reading of `pin_list_ok.s` after `textPre`. -/
theorem code_at {k : Nat} (hk : XInfixAt ConLecheX86.Text.F9A2.fn.pin_list_ok k) :
    XInfixAt code (k + textPre.length) := by
  rw [code_in_text] at hk
  exact XInfixAt.append_left (XInfixAt.append_right hk)

/-- **`pin_link_ok` meets `pinLinkOkC`**: the code the reader reads from the pinned text, placed anywhere in any host program, for every input, every caller's frame
and return address. -/
theorem pin_link_ok_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F9A2.fn.pin_list_ok k) :
    pinLinkOkC.Meets 0 (Kraken.Labels.label! "pin_link_ok") :=
  pinLinkOk_meets_code (code_at hk)

end ConLecheX86.Prove.F9.PinLinkOk
