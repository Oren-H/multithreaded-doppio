import ConLecheX86.Prove.F11.DpinsCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F1.Decl (BlockAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons)

namespace ConLecheX86.Prove.F11.Pins

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Code.IbTargetPins (code)

variable [XHost] (T : TierI)

namespace R3

/-- The memory of a fragment's WP, strengthened. -/
theorem wpS_mem {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M M' : DataMem → Prop} (h : ∀ m, M m → M' m) (h' : wpS p Q E s M') : wpS p Q E s M :=
  fun m hm => h' m (h m hm)

theorem w32_eq (a : BitVec 64) (vs : List (BitVec 32)) : W32 a vs = X86WP.Heap.pointsToWords32 a vs := by
  induction vs generalizing a with
  | nil => rfl
  | cons v vs ih =>
    show ((a ↦₃₂ v) ∗ W32 (a + 4#64) vs) = ((a ↦₃₂ v) ∗ X86WP.Heap.pointsToWords32 (a + 4#64) vs)
    rw [ih]

/-- A cut's memory with a piece in front: the piece dropped. -/
theorem memC_drop {X P : SepProp} {m : DataMem} (hm : m ⊨ X ∗ P) : m ⊨ P := Satisfies.drop_left hm

theorem ent_front {P Q X : SepProp} (h : P ⊢ X ∗ anyHeap) : (P ∗ Q) ⊢ X ∗ anyHeap := by
  refine entails_trans (sepConj_mono_left h) ?_
  rw [sepConj_assoc]; exact sepConj_mono_right (entails_anyHeap _)

theorem ent_skip {P Q X : SepProp} (h : Q ⊢ X ∗ anyHeap) : (P ∗ Q) ⊢ X ∗ anyHeap := by
  refine entails_trans (sepConj_mono_right h) ?_
  rw [sepConj_left_comm]; exact sepConj_mono_right (entails_anyHeap _)

theorem ent_two {P X Y : SepProp} (hP : ROPlain P) (h1 : P ⊢ X ∗ anyHeap) (h2 : P ⊢ Y ∗ anyHeap) :
    P ⊢ (X ∗ Y) ∗ anyHeap := by
  refine entails_trans (Lend.dup hP) (entails_trans (sepConj_mono h1 h2) ?_)
  rw [sepConj_assoc, sepConj_left_comm anyHeap Y, ← sepConj_assoc]
  exact sepConj_mono_right (entails_anyHeap _)

/-- Two words of the RS entry `c` (`RS_NAME` and `RS_TGT`), read-only, at `A = shRecs + 48 c`. -/
theorem rs_cells (a : PinsA) (w : W) (c : Nat) (h : 6 * c + 2 < w.rw.length) :
    W.cells a w ⊢ (((shRecs a.hdr + BitVec.ofNat 64 (48 * c)) ↦₆₄ᵣ w.rw.getD (6 * c) 0#64) ∗
      ((shRecs a.hdr + BitVec.ofNat 64 (48 * c) + 16#64) ↦₆₄ᵣ w.rw.getD (6 * c + 2) 0#64)) ∗ anyHeap := by
  have e1 : shRecs a.hdr + BitVec.ofNat 64 (8 * (6 * c)) = shRecs a.hdr + BitVec.ofNat 64 (48 * c) := by
    rw [show 8 * (6 * c) = 48 * c by omega]
  have e2 : shRecs a.hdr + BitVec.ofNat 64 (8 * (6 * c + 2)) =
      shRecs a.hdr + BitVec.ofNat 64 (48 * c) + 16#64 := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have o1 := words64RO_one (shRecs a.hdr) w.rw (6 * c) (by omega)
  have o2 := words64RO_one (shRecs a.hdr) w.rw (6 * c + 2) h
  rw [e1] at o1; rw [e2] at o2
  refine ent_two (ROPlain.wcells a w) ?_ ?_ <;> unfold W.cells
  · exact ent_skip (ent_skip (ent_skip (ent_front (ent_front o1))))
  · exact ent_skip (ent_skip (ent_skip (ent_front (ent_front o2))))

/-- The header words `SH_RECS` (word 8) and `SH_NR` (word 1), read-only, at `A = pa`. -/
theorem hdr_cells (a : PinsA) (w : W) (hl : a.hdr.length = shWords) (A : BitVec 64) (hA : A = a.pa) :
    W.cells a w ⊢ (((A + 64#64) ↦₆₄ᵣ a.hdr.getD 8 0#64) ∗ ((A + 8#64) ↦₆₄ᵣ a.hdr.getD 1 0#64)) ∗ anyHeap := by
  subst hA
  have o1 := words64RO_one a.pa a.hdr 8 (by rw [hl]; decide)
  have o2 := words64RO_one a.pa a.hdr 1 (by rw [hl]; decide)
  refine ent_two (ROPlain.wcells a w) ?_ ?_ <;> unfold W.cells
  · exact ent_front o1
  · exact ent_front o2

/-- The live list is readable (it lies in the room's writable bytes). -/
theorem list_rd {rt L top lim : BitVec 64} {lv : List (BitVec 32)} (hw : WrOK rt (lim.toNat - rt.toNat))
    (hok : ListsOK rt L lv top) (htl : top.toNat ≤ lim.toNat) : RdOK L (4 * lv.length) := by
  obtain ⟨h1, h2, h3⟩ := hok
  have := RdOK.of_wr (hw.sub (L.toNat - rt.toNat) (4 * lv.length) (by omega))
  have e : rt + BitVec.ofNat 64 (L.toNat - rt.toNat) = L := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := L.isLt; have := rt.isLt
    rw [Nat.mod_eq_of_lt (by omega : L.toNat - rt.toNat < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  rwa [e] at this

end R3

open R3

end ConLecheX86.Prove.F11.Pins
