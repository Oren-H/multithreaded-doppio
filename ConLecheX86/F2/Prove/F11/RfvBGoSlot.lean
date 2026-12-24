import ConLecheX86.F2.Prove.F11.RfvBGoREntry
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
namespace ConLecheX86.F2.Prove.F11.RfvB.GoM

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rfv ConLecheX86.Prove.F11.Rfv.GoM
open_if_ns ConLecheX86.Prove.F11.Replace
open ConLecheX86.F2.Prove.F11.RfvBCode
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.RfvB
/-- The slot's byte offset `16 j`: a multiple of 16, its word pair inside the area. -/
theorem slotJ_facts (t : MachineData) :
    (16 * slotIx t) % 16 = 0 ∧ 16 * slotIx t / 16 = slotIx t ∧ 16 * slotIx t / 8 + 1 < aWords := by
  have := slotIx_lt t
  refine ⟨?_, ?_, ?_⟩ <;> lia

/-- **The text's slot address is `slotAddr`** (as the sum `wbase + ofNat (16 j)` of `slot_split`). -/
theorem slot_text10 (wbase key : BitVec 64) (t : MachineData) (hk : key = keyOf t) :
    wbase + ((11400714819323198485#64 * key) >>> 44 &&& 18446744073709551600#64) + 10485760#64 =
      wbase + BitVec.ofNat 64 (16 * slotIx t) := by
  subst hk
  have hl : slotOf (keyOf t) < 65536 := slotOf_lt (keyOf t)
  have e : slotIx t = 655360 + slotOf (keyOf t) := rfl
  rw [slot_off, BitVec.add_assoc]
  refine congrArg (wbase + ·) ?_
  apply BitVec.eq_of_toNat_eq
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  lia

end ConLecheX86.F2.Prove.F11.RfvB.GoM
