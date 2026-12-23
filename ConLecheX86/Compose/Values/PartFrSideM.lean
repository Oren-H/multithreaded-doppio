import ConLecheX86.Check.Statement2
import ConLecheX86.M1.Layout
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.Prove.F0.LayoutFactsM
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F9.ClPartsEL
import ConLecheX86.Prove.F9.ClPartsELM
import ConLecheX86.Prove.F9.ClEnvGeomM

open Kraken.X64

open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Model.Layout (W_STACK_LO C_STACK_SLACK W_SMALL_MIN)
open ConLecheX86.Prove.F0.LayoutMap
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK)
open ConLecheX86.Prove.F9.ClCheck.EL (lo)
open ConLecheX86.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is top stack_facts stk_numsM)

namespace ConLecheX86.Compose.ValuesM

/-- **The room side of `FrSide.fr_args`, over the map**: the stack area reaches from `lo a` to the call's
`rsp = top a - 8`, which is `(mapOf a).stackHi - 8 - W_STACK_LO` bytes, so a reservation of `D + 16` of at most
that many bytes fits. Only `BootOK` and `ELM.ElOK` are needed. -/
theorem w287_fr_room {D : Nat} (a : CallArgs) (hb : BootOK a) (hok : ElOK a)
    (hs : SliceOk a.work a.wlen) (hD : D + 16 ≤ (mapOf a).stackHi - 8 - W_STACK_LO) :
    (lo a).toNat + (D + 16) ≤ (top a - 8#64).toNat := by
  have hW := ConLecheX86.Prove.F9.ClEnvGeomM.wEnd_of_call hb hok hs
  have hM := mapOf_is hok
  have hsm := hM.stackOK.lt_small
  have hle := hM.small_le_endB
  obtain ⟨hsl, h8, -, -⟩ := stack_facts hok
  obtain ⟨-, er, -, el⟩ := stk_numsM (Wof a) (mapOf a).endB (mapOf a).stackHi hW (by omega) (by omega)
    (by omega)
  simp only [lo, top]
  rw [er, el]
  omega

end ConLecheX86.Compose.ValuesM

/-! ## The axioms of what this file adds -/
