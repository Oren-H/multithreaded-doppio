import ConLecheX86.Prove.F9.PinsC.Iface
import ConLecheX86.Prove.Store.Bits
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of outcome_tail ends_tail)

namespace ConLecheX86.Prove.F9.PinsC.PinTermGuard

/-! ## The code -/

def b1 : Program := ⸨prog|
pin_term_guard__no:
  xorl %eax, %eax
  retq⸩

/-! ## The header word: the three masks of the text -/

/-- `andl $0xFFFF0000` on the low half of a header word keeps the range field (bits 16..31). -/
theorem hi_toNat (w : BitVec 64) : (BitVec.setWidth 32 w &&& 4294901760#32).toNat = fld w 16 16 * 65536 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth]
  have e : (4294901760#32).toNat = (2 ^ 16 - 1) <<< 16 := by decide
  rw [e, and_mask]
  unfold fld
  simp only [Nat.reducePow]
  omega

/-- `testl $256` on the low half of a header word reads bit 8 (F_FVAR). -/
theorem b8_toNat (w : BitVec 64) : (BitVec.setWidth 32 w &&& 256#32).toNat = fld w 8 1 * 256 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth]
  have e : (256#32).toNat = (2 ^ 1 - 1) <<< 8 := by decide
  rw [e, and_mask]
  unfold fld
  simp only [Nat.reducePow]
  omega

/-- `testl $512` on the low half of a header word reads bit 9 (F_LPARAM). -/
theorem b9_toNat (w : BitVec 64) : (BitVec.setWidth 32 w &&& 512#32).toNat = fld w 9 1 * 512 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth]
  have e : (512#32).toNat = (2 ^ 1 - 1) <<< 9 := by decide
  rw [e, and_mask]
  unfold fld
  simp only [Nat.reducePow]
  omega

theorem hi_ne_sat {w : BitVec 64} (h : (BitVec.setWidth 32 w &&& 4294901760#32 == 4294901760#32) = false) :
    fld w 16 16 ≠ satLbr := by
  intro he
  apply beq_eq_false_iff_ne.mp h
  apply BitVec.eq_of_toNat_eq
  rw [hi_toNat, he]
  rfl

theorem hi_zero {w : BitVec 64} (h : BitVec.setWidth 32 w &&& 4294901760#32 = 0#32) : fld w 16 16 = 0 := by
  have := congrArg BitVec.toNat h
  rw [hi_toNat, BitVec.toNat_ofNat] at this
  omega

theorem hi_ne_zero {w : BitVec 64} (h : (BitVec.setWidth 32 w &&& 4294901760#32 == 0#32) = false) :
    fld w 16 16 ≠ 0 := by
  intro he
  apply beq_eq_false_iff_ne.mp h
  apply BitVec.eq_of_toNat_eq
  rw [hi_toNat, he]
  rfl

theorem b8_zero {w : BitVec 64} (h : BitVec.setWidth 32 w &&& 256#32 = 0#32) : ¬ fld w 8 1 = 1 := by
  have := congrArg BitVec.toNat h
  rw [b8_toNat, BitVec.toNat_ofNat] at this
  omega

theorem b8_one {w : BitVec 64} (h : (BitVec.setWidth 32 w &&& 256#32 == 0#32) = false) : fld w 8 1 = 1 := by
  have hlt : fld w 8 1 < 2 := by unfold fld; omega
  have hne : fld w 8 1 ≠ 0 := by
    intro he
    apply beq_eq_false_iff_ne.mp h
    apply BitVec.eq_of_toNat_eq
    rw [b8_toNat, he]
    rfl
  omega

theorem b9_zero {w : BitVec 64} (h : BitVec.setWidth 32 w &&& 512#32 = 0#32) : ¬ fld w 9 1 = 1 := by
  have := congrArg BitVec.toNat h
  rw [b9_toNat, BitVec.toNat_ofNat] at this
  omega

theorem b9_one {w : BitVec 64} (h : (BitVec.setWidth 32 w &&& 512#32 == 0#32) = false) : fld w 9 1 = 1 := by
  have hlt : fld w 9 1 < 2 := by unfold fld; omega
  have hne : fld w 9 1 ≠ 0 := by
    intro he
    apply beq_eq_false_iff_ne.mp h
    apply BitVec.eq_of_toNat_eq
    rw [b9_toNat, he]
    rfl
  omega

/-! ## The model's guard -/

/-! ## The ends of the function -/

variable [XHost]

omit [XHost] in
theorem call0_of_sat {P : SepProp} {ra : Int64} {s : MachineData} (hal : s.regs.rsp.toBitVec.toNat % 16 = 8)
    (hdf : s.df = false) (hm : s.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ P) :
    Kraken.X64.SysV.Call 0 (SepProp.Satisfies P) ra s := by
  refine ⟨hal, hdf, ?_⟩
  refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun m' hm' => ?_) (sat_split_retCell hm)
  have h0 : m' ⊨ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ P := by
    rw [memRegion_zero, emp_sepConj]; exact hm'
  exact sat_split_region (by decide) h0

/-! ## The cut table: one cut at the entry -/

end ConLecheX86.Prove.F9.PinsC.PinTermGuard
