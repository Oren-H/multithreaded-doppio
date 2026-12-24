import ConLecheX86.F2.Prove.F9.ClEnvGeomM
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Hand.Prove.F0.MasksLayout

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Model.Layout (W_STACK_LO)
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F9.ClCheck (zbytes zb_region Wof BootOK)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK top lo mapOf mapOf_is stack_facts stk_numsM)
open ConLecheX86.Hand.Prove.F0.MasksLayout

namespace ConLecheX86.F2.Compose.Bridge.StackMasks

/-- The bottom of the reader's stack. -/
def loR (a : CallArgs) : BitVec 64 := lo a + BitVec.ofNat 64 RD_LOW

/-- It is the first byte of the stack's region. -/
theorem loR_lo (a : CallArgs) : loR a = lo a := by
  unfold loR
  rw [show BitVec.ofNat 64 RD_LOW = 0#64 from rfl]
  exact BitVec.add_zero _

/-- Both maps have a stack that is far longer than what the reader asks. -/
theorem stackHi_room {M : LMap} {L : Nat} (hM : M.Is L) : W_STACK_LO + RD_LOW + 65536 ≤ M.stackHi := by
  rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · decide
  · show W_STACK_LO + RD_LOW + 65536 ≤ ConLecheX86.F2.Model.Layout.W_STACK_HI_SM
    decide

section
variable {a : CallArgs} {sp : BitVec 64}

/-- Where the reader's stack begins and ends. -/
theorem loR_nums (hb : BootOK a) (hok : ElOK a) (hs : SliceOk a.work a.wlen) (hsp : sp = top a - 8#64) :
    (lo a).toNat = (Wof a).toNat + W_STACK_LO ∧ (loR a).toNat = (Wof a).toNat + W_STACK_LO + RD_LOW ∧ sp.toNat = (Wof a).toNat + (mapOf a).stackHi - 8 ∧
      W_STACK_LO + RD_LOW + 65536 ≤ (mapOf a).stackHi := by
  have hW := ConLecheX86.F2.Prove.F9.ClEnvGeomM.wEnd_of_call hb hok hs
  have hM := mapOf_is hok
  have hsm := hM.stackOK.lt_small
  have hle := hM.small_le_endB
  have hr := stackHi_room hM
  obtain ⟨hsl, h8, -, -⟩ := stack_facts hok
  obtain ⟨-, er, -, el⟩ := stk_numsM (Wof a) (mapOf a).endB (mapOf a).stackHi hW (by omega) (by omega) (by omega)
  have e1 : (lo a).toNat = (Wof a).toNat + W_STACK_LO := el
  have c1 : W_STACK_LO = 1073741824 := rfl
  have c2 : RD_LOW = 0 := rfl
  refine ⟨e1, ?_, by rw [hsp]; exact er, hr⟩
  show (lo a + BitVec.ofNat 64 RD_LOW).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, e1]
  omega

/-- The access to the reader's stack, from the access to the stack's region. -/
theorem stackArea_loR [XHost] (hb : BootOK a) (hok : ElOK a) (hs : SliceOk a.work a.wlen) (hsp : sp = top a - 8#64) (h : X86WP.Mech.StackArea (lo a) sp) :
    X86WP.Mech.StackArea (loR a) sp := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨n1, n2, n3, n4⟩ := loR_nums hb hok hs hsp
  exact ⟨by omega, h2, h3.sub RD_LOW (sp.toNat + 8 - (loR a).toNat) (by omega)⟩

/-- **The stack's zero bytes as the reader takes them.** -/
theorem stack_split (hb : BootOK a) (hok : ElOK a) (hs : SliceOk a.work a.wlen) (hsp : sp = top a - 8#64) :
    zbytes (lo a) ((mapOf a).stackHi - 8 - W_STACK_LO) ⊢ memRegion (loR a) (sp.toNat - (loR a).toNat) := by
  obtain ⟨h1, h2, h3, h4⟩ := loR_nums hb hok hs hsp
  have hlen : (mapOf a).stackHi - 8 - W_STACK_LO = sp.toNat - (loR a).toNat := by
    have c : RD_LOW = 0 := rfl
    omega
  rw [hlen, loR_lo]
  exact zb_region _ _

end

end ConLecheX86.F2.Compose.Bridge.StackMasks
