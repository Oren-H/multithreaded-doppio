import ConLecheX86.Prove.Kept.FreshStep
import X86WP.Heap.Field
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Kept.Fresh (FArgs freshStore NameOK)
open ConLecheX86.Prove.Exit (GiveUpAt)

namespace ConLecheX86.Prove.Kept.CtPut

variable [XHost]

omit [XHost] in
/-- The low half of a register, from its `toNat % 2^32`. -/
theorem low32 {r : BitVec 64} {v : Nat} (h : r.toNat % 2 ^ 32 = v) :
    BitVec.setWidth 32 r = BitVec.ofNat 32 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- The five pieces below the return cell at the return of the fresh path (the 16 bytes under `kr_fresh`'s frame,
its return cell, the pad, the two saved words) are the reservation of 48 bytes. -/
theorem frame48 (r a b : BitVec 64) :
    (memRegion (r - 48#64) 16 ∗ memRegion (r - 32#64) 8 ∗ memRegion (r - 24#64) 8 ∗ ((r - 16#64) ↦₆₄ a) ∗
      ((r - 8#64) ↦₆₄ b)) ⊢ memRegion (r - 48#64) 48 := by
  have e1 := memRegion_split (r - 48#64) 16 32 (by decide)
  have e2 := memRegion_split (r - 32#64) 8 24 (by decide)
  have e3 := memRegion_split (r - 24#64) 8 16 (by decide)
  have e4 := memRegion_split (r - 16#64) 8 8 (by decide)
  rw [show r - 48#64 + BitVec.ofNat 64 16 = r - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at e1
  rw [show r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at e2
  rw [show r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at e3
  rw [show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at e4
  rw [show (48 : Nat) = 16 + 32 from rfl, e1, show (32 : Nat) = 8 + 24 from rfl, e2,
    show (24 : Nat) = 8 + 16 from rfl, e3, show (16 : Nat) = 8 + 8 from rfl, e4]
  exact SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _))))

omit [XHost] in
/-- Two ghost values out of a post `∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b`. -/
theorem sat_open2 {α β : Type} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F)) : ∃ a b, φ a b ∧ m ⊨ A ∗ B ∗ (C a b ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, hh.1, h, hh.2, hk⟩

/-- `sat_open2` under a WP judgement. -/
theorem wpS_open2 {α β : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp}
    (h : ∀ a b, φ a b → wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ (C a b ∗ F)))) :
    wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F))) :=
  fun m hm => let ⟨a, b, hφ, hm'⟩ := sat_open2 hm; h a b hφ m hm'

end ConLecheX86.Prove.Kept.CtPut
