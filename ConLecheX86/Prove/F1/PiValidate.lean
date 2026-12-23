import ConLecheX86.Prove.F1.ValLink
import ConLecheX86.Prove.F1.PvUnsafe
import ConLecheX86.Prove.F1.PvFlags
import ConLecheX86.Prove.F1.PvNParams

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F1.PiValidate

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.ValLink

/-- Every handle of the id maps is below `2 ^ 32` and decodes at its kind (M5's `Rel`: the written maps hold
32-bit words; `namesDec`, `exprsDec`). -/
def HandlesOK (p : PState) : Prop :=
  (∀ (i : Nat) (h : Handle), p.names[i]? = some h → h < 2 ^ 32 ∧ (p.st.viewN? h).isSome) ∧
  (∀ (i : Nat) (h : Handle), p.exprs[i]? = some h → h < 2 ^ 32 ∧ (p.st.viewE? h).isSome)

variable [XHost]

/-! ### Pure facts of the call arguments -/

end ConLecheX86.Prove.F1.PiValidate
