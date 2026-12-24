import ConLecheX86.Hand.Prove.Lpu.Subset
import ConLecheX86.Hand.Prove.Lpu.CodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F1.Decl (u32At)
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.F9.Lp (PsOK names words32RO_split0 words32RO_splitB1)

namespace ConLecheX86.Hand.Prove.Lpu.Sub

open ConLecheX86.Hand.Prove.Lpu.Code (k24 k25 k26 k27 k28 k29 k30 codeSub)
open ConLecheX86.Hand.Lp (DictOK)
variable [XHost]

/-- **`lpu_subset` meets `lpuSubsetC`**: the code the reader reads from the text (the last function of `lpu.s`),
placed anywhere in any host program, for every input, every caller's frame and return address. -/
theorem lpu_subset_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.lpu k) :
    lpuSubsetC.Meets 0 (Kraken.Labels.label! "lpu_subset") := by
  rw [ConLecheX86.Hand.Prove.Lpu.Code.code_eq_text] at hk
  exact lpuSubset_meets_code hk.append_left.append_right

end ConLecheX86.Hand.Prove.Lpu.Sub
