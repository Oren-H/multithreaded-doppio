import ConLecheX86.Prove.F9.BlkMember
import ConLecheX86Text.F9A2

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.F9.BlkMember

/-- The functions of `pin_list_ok.s` before `blk_member` (`pin_list_ok`, `pin_link_ok`): 255 directives. -/
def front : Program := ConLecheX86.Text.F9A2.fn.pin_list_ok.take 255

/-- **The hand-written blocks are the end of the reader's reading of `pin_list_ok.s`**. -/
theorem code_in_text : ConLecheX86.Text.F9A2.fn.pin_list_ok = front ++ code := by
  have h : ConLecheX86.Text.F9A2.fn.pin_list_ok.drop 255 = code := by rfl
  rw [front, ← h, List.take_append_drop]

variable [XHost]

/-- **`blk_member` meets `blkMemberC`**: the code the reader reads from the pinned text, placed anywhere in any host program, for every input, every caller's
frame and return address. -/
theorem blk_member_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F9A2.fn.pin_list_ok k) :
    blkMemberC.Meets 0 (Kraken.Labels.label! "blk_member") := by
  rw [code_in_text] at hk
  exact blkMember_meets_code hk.append_right

end ConLecheX86.Prove.F9.BlkMember
