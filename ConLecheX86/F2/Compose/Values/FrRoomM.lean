import ConLecheX86.Check.Statement2
import ConLecheX86.F2.Model.Layout
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F9.ClPartsELM

open Kraken.X64

open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Model.Layout (W_STACK_HI W_STACK_HI_SM W_STACK_LO W_END)

namespace ConLecheX86.F2.Compose.ValuesM

theorem stackHi_ge_small (a : CallArgs) :
    W_STACK_HI_SM ≤ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).stackHi := by
  unfold ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf ConLecheX86.F2.Prove.F0.LayoutMap.ofL
  split
  · show W_STACK_HI_SM ≤ W_STACK_HI
    decide
  · show W_STACK_HI_SM ≤ W_STACK_HI_SM
    exact Nat.le_refl _

theorem room_of_small {D : Nat} (h2 : D + 16 ≤ W_STACK_HI_SM - 8 - W_STACK_LO) :
    ∀ a, ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a →
      D + 16 ≤ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).stackHi - 8 - W_STACK_LO := by
  intro a _
  have := stackHi_ge_small a
  omega

end ConLecheX86.F2.Compose.ValuesM
