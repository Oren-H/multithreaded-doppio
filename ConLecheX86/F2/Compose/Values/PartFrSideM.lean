import ConLecheX86.Check.Statement2
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.F2.Model.Layout
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutFactsM
import ConLecheX86.F2.Prove.F9.ClPartsELM

open Kraken.X64

open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.F2.Model.Layout (W_STACK_LO C_STACK_SLACK W_SMALL_MIN)
open ConLecheX86.F2.Prove.F0.LayoutMap
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK padOf)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is top lo stack_facts stk_numsM)

namespace ConLecheX86.F2.Compose.ValuesM

theorem wEnd_of_call {a : CallArgs} (hb : BootOK a) (he : ElOK a)
    (hs : SliceOk a.work a.wlen) : (Wof a).toNat + (mapOf a).endB ≤ 2 ^ 64 := by
  have hM := mapOf_is he
  have hle := hM.ok.endB_le
  unfold ElOK Lof at he
  unfold Lof at hle
  unfold BootOK at hb
  unfold SliceOk at hs
  have hW : (Wof a).toNat = a.work.toNat + (padOf a.work).toNat := by
    show (a.work + padOf a.work).toNat = _
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by unfold W_SMALL_MIN at he; omega)]
  rw [hW]; omega

theorem w287_fr_room {D : Nat} (a : CallArgs) (hb : BootOK a) (hok : ElOK a)
    (hs : SliceOk a.work a.wlen) (hD : D + 16 ≤ (mapOf a).stackHi - 8 - W_STACK_LO) :
    (lo a).toNat + (D + 16) ≤ (top a - 8#64).toNat := by
  have hW := wEnd_of_call hb hok hs
  have hM := mapOf_is hok
  have hsm := hM.stackOK.lt_small
  have hle := hM.small_le_endB
  obtain ⟨hsl, h8, -, -⟩ := stack_facts hok
  obtain ⟨-, er, -, el⟩ := stk_numsM (Wof a) (mapOf a).endB (mapOf a).stackHi hW (by omega) (by omega)
    (by omega)
  simp only [lo, top]
  rw [er, el]
  omega

end ConLecheX86.F2.Compose.ValuesM
