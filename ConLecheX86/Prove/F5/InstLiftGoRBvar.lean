import ConLecheX86.Prove.F5.InstLiftGoRNotapp

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.F5.InstLift.Go

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift

theorem ig_sat_openE {α : Type} {A B F : SepProp} {P : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, P a) ∗ F)) : ∃ a, m ⊨ A ∗ B ∗ (P a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepExists_sepConj P F, sepConj_sepExists B, sepConj_sepExists A] at hh
  obtain ⟨a, hh⟩ := hh
  exact ⟨a, h, hh, hk⟩

theorem ig_sat_pure {φ : Prop} {A B C F : SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F)) : φ ∧ m ⊨ A ∗ B ∗ (C ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hk⟩

theorem ig_any_frame {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

theorem ig_any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact ig_any_frame hm

variable [XHost]

theorem ig_wpS_openE {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {P : α → SepProp}
    (h : ∀ a, wpS p Q E s (Satisfies (A ∗ B ∗ (P a ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, P a) ∗ F))) :=
  fun m hm => let ⟨a, hm'⟩ := ig_sat_openE hm; h a m hm'

theorem ig_wpS_pure {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B C F : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ (C ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F))) :=
  fun m hm => let ⟨hφ, hm'⟩ := ig_sat_pure hm; h hφ m hm'

/-- The reservation with the pad and the callee's return cell apart (PaBVar's `grant_pad_call`). -/
theorem ig_pad_call (r : BitVec 64) {dd : Nat} (h16 : 16 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) dd =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ memRegion (r - 16#64 - BitVec.ofNat 64 (dd - 16)) (dd - 16)) := by
  rw [il_region2 _ h16 hd]
  have ea : r - 16#64 - BitVec.ofNat 64 (dd - 16) = r - BitVec.ofNat 64 dd := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := r.isLt
    lia
  rw [ea]

theorem ig_call16 {d : Nat} {r : BitVec 64} (h : StackAt (d + 16) r) (hd : d + 16 < 2 ^ 64) :
    StackAt d (r - 16#64) := by
  have e : r - 16#64 - BitVec.ofNat 64 d = r - BitVec.ofNat 64 (d + 16) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 d = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine ⟨h.1.within ?_, h.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> lia

/-- The cell index of `movl -4(%r8,%rcx,4)` with `r8 = top`, `rcx = -(j - c)`: `k - 1 - (j - c)`. -/
theorem ig_neg_idx (top J C : BitVec 64) (L : Nat) (hL : 4 * L ≤ top.toNat) (hCJ : C.toNat ≤ J.toNat)
    (hd : J.toNat - C.toNat < L) :
    (top + -(J - C) * 4#64 - 4#64 - (top - BitVec.ofNat 64 (4 * L))).toNat / 4 = L - 1 - (J.toNat - C.toNat) := by
  have hx : top + -(J - C) * 4#64 - 4#64 - (top - BitVec.ofNat 64 (4 * L)) =
      BitVec.ofNat 64 (4 * (L - 1 - (J.toNat - C.toNat))) := by
    apply BitVec.eq_of_toNat_eq
    have := top.isLt; have := J.isLt; have := C.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_mul, BitVec.toNat_ofNat]
    lia
  rw [hx, BitVec.toNat_ofNat]
  have := top.isLt
  lia

end ConLecheX86.Prove.F5.InstLift.Go
