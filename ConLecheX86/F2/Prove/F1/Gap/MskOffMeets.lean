import ConLecheX86.F2.Prove.F1.MskOff
import ConLecheX86.F2.Prove.F1.Gap.MskOffC
import ConLecheX86.FlushCone.Prove.Cap16.RehashCells
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.F1.Apply (IdImg IdCells MaskCells xmB lmB offIds)
open ConLecheX86.Prove.Cap16 (store32_eq_heap32)
open ConLecheX86.F2.Prove.F1.MskOff (mskOffW)

namespace ConLecheX86.F2.Prove.F1.Gap

/-- The cells of the maps' image but for the three words and the masks' place. -/
def OffRest (S : BitVec 64) (m : IdImg) : SepProp :=
  ((S + 1024#64) ↦₆₄ m.nm.base) ∗ ((S + 1032#64) ↦₆₄ m.lv.base) ∗ ((S + 1048#64) ↦₆₄ BitVec.ofNat 64 m.nn) ∗ ((S + 1056#64) ↦₆₄ BitVec.ofNat 64 m.nl) ∗
    ((S + 1064#64) ↦₆₄ BitVec.ofNat 64 m.ne) ∗ ConLecheX86.Prove.Store.pointsToWords32 m.nm.base m.nm.cells ∗ ConLecheX86.Prove.Store.pointsToWords32 m.lv.base m.lv.cells ∗
    ConLecheX86.Prove.Store.pointsToWords32 m.ex.base m.ex.cells ∗ ConLecheX86.Prove.Store.pointsToWords32 (lmB S) m.lvm ∗ ((S + 4036#64) ↦₃₂ BitVec.ofNat 32 m.tab.n) ∗
    ((S + 3133440#64) ↦₆₄* ConLecheX86.F2.Prove.F1.Masks.packs m.tab.keys m.tab.bits)

theorem cells_split (S : BitVec 64) (m : IdImg) :
    IdCells S m = ((((S + 1040#64) ↦₆₄ m.ex.base) ∗ ((S + 1072#64) ↦₆₄ BitVec.ofNat 64 m.cap) ∗ ((S + 4048#64) ↦₆₄ BitVec.ofNat 64 m.xl) ∗ X86WP.Heap.pointsToWords32 (xmB m.ex.base) m.exm) ∗
      OffRest S m) := by
  unfold IdCells MaskCells OffRest
  rw [← store32_eq_heap32]
  ac_rfl

/-- **The masks' place, zero, is the end of the levels' list.** -/
theorem tail_back {m : IdImg} (h : OffOK m) :
    ConLecheX86.Prove.Store.pointsToWords32 m.lv.base (m.lv.cells ++ List.replicate m.xl 0#32) =
      (ConLecheX86.Prove.Store.pointsToWords32 m.lv.base m.lv.cells ∗ X86WP.Heap.pointsToWords32 (xmB m.ex.base) (List.replicate m.xl 0#32)) := by
  by_cases h0 : m.xl = 0
  · rw [h0, List.replicate_zero, List.append_nil]
    exact (sepConj_emp _).symm
  · rw [ConLecheX86.Prove.Store.pointsToWords32_append, h.lv h0, h.at_ h0, store32_eq_heap32 (m.lv.base + _)]

theorem cells_off (S : BitVec 64) {m : IdImg} (h : OffOK m) :
    IdCells S (offIds m) = ((((S + 1040#64) ↦₆₄ m.ex.base) ∗ ((S + 1072#64) ↦₆₄ BitVec.ofNat 64 (m.cap + m.xl)) ∗ ((S + 4048#64) ↦₆₄ 0#64) ∗
      X86WP.Heap.pointsToWords32 (xmB m.ex.base) (List.replicate m.xl 0#32)) ∗ OffRest S m) := by
  have e : IdCells S (offIds m) = ((((S + 1040#64) ↦₆₄ m.ex.base) ∗ ((S + 1072#64) ↦₆₄ BitVec.ofNat 64 (m.cap + m.xl)) ∗ ((S + 4048#64) ↦₆₄ 0#64) ∗ emp) ∗ OffRest S (offIds m)) :=
    cells_split S (offIds m)
  rw [e]
  unfold OffRest offIds
  dsimp only
  rw [tail_back h, sepConj_emp]
  ac_rfl

variable [XHost]

/-- **`msk_off` meets the contract that `ps_id` calls**, when it meets its own. -/
theorem mskOff_of {d : Nat} {e : Int64} (h : mskOffW.Meets d e) : mskOffC.Meets d e := by
  refine Contract.Meets.refine h fun m t mm R hargs hacc _ => ?_
  refine ⟨⟨m.ex.base, m.cap, m.xl, m.exm⟩, OffRest t.noMem.regs.r14.toBitVec m, ?_, ⟨hargs.xlen, hargs.two⟩, hacc, fun s => ?_, fun s hs => ?_, fun _ _ hs => hs.elim⟩
  · show IdCells _ m ⊢ _
    rw [cells_split]
    exact entails_refl _
  · show _ ⊢ IdCells _ (offIds m)
    rw [cells_off _ hargs]
    exact entails_refl _
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hs
    exact ⟨⟨h1, h2, h3⟩, h4, h7, h6, h5, h8⟩

end ConLecheX86.F2.Prove.F1.Gap
