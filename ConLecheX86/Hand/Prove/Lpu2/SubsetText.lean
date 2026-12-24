import ConLecheX86.Hand.Prove.Lpu2.Subset
import ConLecheX86.Hand.Prove.Lpu2.CodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.F9.Lp (PsOK names words32RO_split0 words32RO_splitB1)
open ConLecheX86.Hand.Prove.Lpu.Sub (DictAt MaskIn)

namespace ConLecheX86.Hand.Prove.Lpu2.Sub

open ConLecheX86.Hand.Prove.Lpu2.Code (codeSub)
open ConLecheX86.Hand.Lp (DictOK)
variable [XHost]

/-- **`lpu2_subset` meets `lpu2SubsetC`**: the code the reader reads from the text (the last function of
`lpu2.s`), placed anywhere in any host program, for every input, every caller's frame and return address. -/
theorem lpu2_subset_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.lpu2 k) :
    lpu2SubsetC.Meets 0 (Kraken.Labels.label! "lpu2_subset") := by
  rw [ConLecheX86.Hand.Prove.Lpu2.Code.code_eq_text] at hk
  exact lpu2Subset_meets_code hk.append_right

end ConLecheX86.Hand.Prove.Lpu2.Sub
