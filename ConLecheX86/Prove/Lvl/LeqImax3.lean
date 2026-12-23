import ConLecheX86.Prove.Lvl.LeqImax1

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Prove.Lvl.LvlC ConLecheX86.Prove.Lvl.LeqModel

namespace ConLecheX86.Prove.Lvl.Leq

namespace Imax3

theorem kidsI {st : Store} {h a b : Handle} (hv : st.viewL? h = some (.imax a b))
    (hd : (st.decodeL h).isSome) :
    ∃ la lb, st.decodeL a = some la ∧ st.decodeL b = some lb ∧ st.decodeL h = some (.imax la lb) := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hd
  have hi := decodeL_inv hu
  cases u with
  | imax la lb =>
    obtain ⟨a', b', hv', -, -, ha, hb⟩ := hi
    rw [hv] at hv'; cases hv'
    exact ⟨la, lb, ha, hb, hu⟩
  | zero => rw [hv] at hi; cases hi
  | succ _ => obtain ⟨_, hv', -⟩ := hi; rw [hv] at hv'; cases hv'
  | max _ _ => obtain ⟨_, _, hv', -⟩ := hi; rw [hv] at hv'; cases hv'
  | param _ => obtain ⟨_, hv', -⟩ := hi; rw [hv] at hv'; cases hv'

theorem kidsM {st : Store} {h a b : Handle} (hv : st.viewL? h = some (.max a b))
    (hd : (st.decodeL h).isSome) :
    ∃ la lb, st.decodeL a = some la ∧ st.decodeL b = some lb ∧ st.decodeL h = some (.max la lb) := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hd
  have hi := decodeL_inv hu
  cases u with
  | max la lb =>
    obtain ⟨a', b', hv', -, -, ha, hb⟩ := hi
    rw [hv] at hv'; cases hv'
    exact ⟨la, lb, ha, hb, hu⟩
  | zero => rw [hv] at hi; cases hi
  | succ _ => obtain ⟨_, hv', -⟩ := hi; rw [hv] at hv'; cases hv'
  | imax _ _ => obtain ⟨_, _, hv', -⟩ := hi; rw [hv] at hv'; cases hv'
  | param _ => obtain ⟨_, hv', -⟩ := hi; rw [hv] at hv'; cases hv'

theorem pt32 (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h; exact h

theorem locs (r : BitVec 64) (u w : BitVec 32) :
    memRegion r 8 ∗ ((r + 8#64) ↦₃₂ u) ∗ memRegion (r + 8#64 + 4#64) 4 ∗ ((r + 16#64) ↦₃₂ w) ∗
      memRegion (r + 16#64 + 4#64) 4 ⊢ memRegion r 24 := by
  have e1 : memRegion r 24 = memRegion r 8 ∗ memRegion (r + 8#64) 16 := memRegion_split r 8 16 (by omega)
  have e2 : memRegion (r + 8#64) 16 = memRegion (r + 8#64) 4 ∗ memRegion (r + 8#64 + 4#64) 12 :=
    memRegion_split _ 4 12 (by omega)
  have e3 : memRegion (r + 8#64 + 4#64) 12 = memRegion (r + 8#64 + 4#64) 4 ∗ memRegion (r + 8#64 + 4#64 + 4#64) 8 :=
    memRegion_split _ 4 8 (by omega)
  have e4 : memRegion (r + 8#64 + 4#64 + 4#64) 8 =
      memRegion (r + 8#64 + 4#64 + 4#64) 4 ∗ memRegion (r + 8#64 + 4#64 + 4#64 + 4#64) 4 :=
    memRegion_split _ 4 4 (by omega)
  have a1 : r + 8#64 + 4#64 + 4#64 = r + 16#64 := by bv_omega
  rw [e1, e2, e3, e4, a1]
  refine sepConj_mono_right (SepProp.entails_trans (sepConj_mono_left (pt32 _ _)) ?_)
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (pt32 _ _)))

theorem zext32 {w : BitVec 64} {n : Nat} (h : (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat % 2 ^ 32 = n) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = n := by
  simp only [BitVec.toNat_setWidth] at h ⊢; omega

theorem zx {r : BitVec 64} (h : r.toNat < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = r.toNat := by
  simp only [BitVec.toNat_setWidth]; omega

theorem rot8 {A1 A2 A3 A4 A5 A6 A7 A8 L M R : SepProp} :
    A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ (L ∗ M ∗ R) ⊢ L ∗ M ∗ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ R) :=
  Entails.of_eq (by ac_rfl)

theorem rot3 {X1 X2 X3 L M G : SepProp} : X1 ∗ X2 ∗ X3 ∗ (L ∗ M ∗ G) ⊢ L ∗ M ∗ (X1 ∗ X2 ∗ X3 ∗ G) :=
  Entails.of_eq (by ac_rfl)

/-- The caller's memory at a call that follows a call with no store between them, as `LAt`. -/
theorem rot0 {L M G : SepProp} : L ∗ M ∗ G ⊢ L ∗ M ∗ G := Entails.refl _

/-- A give-up's memory, one factor at a time (`anyHeap` absorbs it). -/
theorem drop {A B : SepProp} : anyHeap ∗ (A ∗ B) ⊢ anyHeap ∗ B := by
  rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)

theorem locs' (r : BitVec 64) (u w : BitVec 32) :
    memRegion r 8 ∗ ((r + 8#64) ↦₃₂ u) ∗ memRegion (r + 12#64) 4 ∗ ((r + 16#64) ↦₃₂ w) ∗
      memRegion (r + 20#64) 4 ⊢ memRegion r 24 := by
  have a1 : r + 12#64 = r + 8#64 + 4#64 := by bv_omega
  have a2 : r + 20#64 = r + 16#64 + 4#64 := by bv_omega
  rw [a1, a2]; exact locs r u w

theorem close {L M S1 S2 S3 S4 S5 R : SepProp} {r : BitVec 64} {u w : BitVec 32} :
    L ∗ M ∗ (((r + 16#64) ↦₃₂ w) ∗ memRegion (r + 12#64) 4 ∗ memRegion (r + 20#64) 4 ∗
      (((r + 8#64) ↦₃₂ u) ∗ memRegion r 8 ∗ S1 ∗ S2 ∗ S3 ∗ S4 ∗ S5 ∗ R)) ⊢
    S1 ∗ S2 ∗ S3 ∗ S4 ∗ S5 ∗ memRegion r 24 ∗ (L ∗ M ∗ R) := by
  refine SepProp.entails_trans (Entails.of_eq (by ac_rfl) : _ ⊢ S1 ∗ S2 ∗ S3 ∗ S4 ∗ S5 ∗
    (memRegion r 8 ∗ ((r + 8#64) ↦₃₂ u) ∗ memRegion (r + 12#64) 4 ∗ ((r + 16#64) ↦₃₂ w) ∗
      memRegion (r + 20#64) 4) ∗ (L ∗ M ∗ R)) ?_
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left (locs' r u w))))))

/-- The labels `xrun` stops at in `c6`. -/
abbrev i6stops : List String := ["lvl_leq_core__r6do"]

theorem loc8412 (r : BitVec 64) :
    memRegion r 24 = memRegion r 8 ∗ memRegion (r + 8#64) 4 ∗ memRegion (r + 12#64) 12 := by
  rw [show (24 : Nat) = 8 + 16 by rfl, memRegion_split r 8 16 (by decide),
    show (16 : Nat) = 4 + 12 by rfl, memRegion_split (r + BitVec.ofNat 64 8) 4 12 (by decide)]
  have e : r + BitVec.ofNat 64 8 + BitVec.ofNat 64 4 = r + 12#64 := by bv_omega
  rw [e]

end Imax3

open Imax1

variable [XHost]

end ConLecheX86.Prove.Lvl.Leq
