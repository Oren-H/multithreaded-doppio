import ConLecheX86Text.Version26
import ConLecheX86.Hand.F2.Prove.Kept.NamesLater.FirstMeets
import ConLecheX86.Hand.F2.Prove.Kept.LpMark.Text
import ConLecheX86.Hand.Prove.Lpu.Meets
import ConLecheX86.Hand.Prove.Lpu.SubsetText
import ConLecheX86.Hand.Prove.Lpu2.Meets

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.Walk.Wrap (wrapC)
open ConLecheX86.Hand.Prove.Lpu2.Top (firstC)

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesLater

/-- Behind `names_first`'s last way out: 3 bytes that no run reaches. -/
def firstGap : Program := ⸨prog|
  xorl %eax, %eax
  retq⸩

set_option maxRecDepth 8192 in
/-- The blocks, and between the two routines the bytes that no run reaches, are the text of `names_first.s`. -/
theorem code_eq_text : ConLecheX86.Text.Version26.fn.names_first = firstCode ++ firstGap ++ replayCode := by rfl

variable [XHost]

/-- **`names_first` meets `firstC`** at every placement of the four texts. -/
theorem names_first_meets {kF kM kL k2 : Nat} (hkF : XInfixAt ConLecheX86.Text.Version26.fn.names_first kF) (hkM : XInfixAt ConLecheX86.Text.Version26.fn.lp_mark kM)
    (hkL : XInfixAt ConLecheX86.Text.Version26.fn.lpu kL) (hk2 : XInfixAt ConLecheX86.Text.Version26.fn.lpu2 k2) (hw : wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    firstC.Meets 0 (Kraken.Labels.label! "names_first") := by
  rw [code_eq_text] at hkF
  exact names_first_meets_code hkF.append_left.append_left hkF.append_right hw (fun ans => LpMark.lp_mark_meets hkM ans) (ConLecheX86.Hand.Prove.Lpu.lpu_go_set_meets hkL)
    (ConLecheX86.Hand.Prove.Lpu.Sub.lpu_subset_meets hkL) (ConLecheX86.Hand.Prove.Lpu2.lpu2_go_meets hk2)

end ConLecheX86.Hand.F2.Prove.Kept.NamesLater
