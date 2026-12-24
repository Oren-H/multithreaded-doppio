import ConLecheX86.F2.Compose.Bridge.StackMasks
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

theorem part287_fr_room {D : Nat} (a : CallArgs) (hb : BootOK a) (hok : ElOK a)
    (hs : SliceOk a.work a.wlen) (hD : D + 16 ≤ (mapOf a).stackHi - 8 - W_STACK_LO - ConLecheX86.Hand.Prove.F0.MasksLayout.RD_LOW) :
    (ConLecheX86.F2.Compose.Bridge.StackMasks.loR a).toNat + (D + 16) ≤ (top a - 8#64).toNat := by
  obtain ⟨-, h2, h3, h4⟩ := ConLecheX86.F2.Compose.Bridge.StackMasks.loR_nums hb hok hs rfl
  omega

end ConLecheX86.F2.Compose.ValuesM
