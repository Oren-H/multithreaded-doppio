import ConLecheX86.Prove.F11.G4T.ClassesCtorsLemmas
import ConLecheX86.Prove.F11.G4Callees
import ConLecheX86.Prove.F11.View
import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4T.ClassesCtors

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G4T.Code.IbClassesCtors (code)

/-! ## The frame: 160 bytes below the entry's `rsp` -/

/-- One cut of owned bytes, at named addresses and sizes. -/
theorem cc_cut (a b : BitVec 64) (i j n : Nat) (hb : a + BitVec.ofNat 64 i = b) (hn : i + j = n)
    (hle : n ≤ 2 ^ 64) : memRegion a n = memRegion a i ∗ memRegion b j := by
  subst hb hn; exact memRegion_split a i j hle

/-- **The entry's stack**: the call's return cell (`r - 160`), the slots `0 ... 40` (`r - 152 ... r - 112`), the
free slots `48 ... 112` (`r - 104`, 72 bytes), the four pushes (`r - 32 ... r - 8`), the area below. -/
theorem cc_frame {lo r : BitVec 64} (h : lo.toNat + 160 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 160#64) 8 ∗ memRegion (r - 152#64) 8 ∗
      memRegion (r - 144#64) 8 ∗ memRegion (r - 136#64) 8 ∗ memRegion (r - 128#64) 8 ∗ memRegion (r - 120#64) 8 ∗
      memRegion (r - 112#64) 8 ∗ memRegion (r - 104#64) 72 ∗ memRegion (r - 32#64) 8 ∗ memRegion (r - 24#64) 8 ∗
      memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 160#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have hsub : (r - 160#64).toNat = r.toNat - 160 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [memRegion_split_below (n := 160) h, hsub]
  have st : ∀ k i : Nat, i ≤ k → k ≤ 160 →
      r - BitVec.ofNat 64 k + BitVec.ofNat 64 i = r - BitVec.ofNat 64 (k - i) := by
    intro k i hi hk; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [show r - BitVec.ofNat 64 160 = r - 160#64 from rfl,
    cc_cut (r - 160#64) (r - 152#64) 8 152 160 (st 160 8 (by decide) (by decide)) rfl (by decide),
    cc_cut (r - 152#64) (r - 144#64) 8 144 152 (st 152 8 (by decide) (by decide)) rfl (by decide),
    cc_cut (r - 144#64) (r - 136#64) 8 136 144 (st 144 8 (by decide) (by decide)) rfl (by decide),
    cc_cut (r - 136#64) (r - 128#64) 8 128 136 (st 136 8 (by decide) (by decide)) rfl (by decide),
    cc_cut (r - 128#64) (r - 120#64) 8 120 128 (st 128 8 (by decide) (by decide)) rfl (by decide),
    cc_cut (r - 120#64) (r - 112#64) 8 112 120 (st 120 8 (by decide) (by decide)) rfl (by decide),
    cc_cut (r - 112#64) (r - 104#64) 8 104 112 (st 112 8 (by decide) (by decide)) rfl (by decide),
    cc_cut (r - 104#64) (r - 32#64) 72 32 104 (st 104 72 (by decide) (by decide)) rfl (by decide),
    cc_cut (r - 32#64) (r - 24#64) 8 24 32 (st 32 8 (by decide) (by decide)) rfl (by decide),
    cc_cut (r - 24#64) (r - 16#64) 8 16 24 (st 24 8 (by decide) (by decide)) rfl (by decide),
    cc_cut (r - 16#64) (r - 8#64) 8 8 16 (st 16 8 (by decide) (by decide)) rfl (by decide)]
  simp only [sepConj_assoc]

/-- The frame's addresses from `b = r - 152`. -/
theorem cc_addrs (r : BitVec 64) :
    r - 152#64 + 152#64 = r ∧ r - 152#64 + 144#64 = r - 8#64 ∧ r - 152#64 + 136#64 = r - 16#64 ∧
      r - 152#64 + 128#64 = r - 24#64 ∧ r - 152#64 + 120#64 = r - 32#64 ∧ r - 152#64 + 48#64 = r - 104#64 ∧
      r - 152#64 + 8#64 = r - 144#64 ∧ r - 152#64 + 16#64 = r - 136#64 ∧ r - 152#64 + 24#64 = r - 128#64 ∧
      r - 152#64 + 32#64 = r - 120#64 ∧ r - 152#64 + 40#64 = r - 112#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem cc_round8_mul8 (n : Nat) : round8 (8 * n) = 8 * n := by unfold round8; lia

/-- A give-up's memory: the frame `R` beside anything. -/
theorem cc_any_rest {P Q R : SepProp} {m : DataMem} (h : P ⊢ R ∗ Q) (hm : m ⊨ P) : m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono h hm
  rw [SepProp.sepConj_comm] at h1
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) h1

/-- A call's pure answer, taken out of the memory `wpS_callHe` hands to the continuation. -/
theorem cc_takePure [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B C D : SepProp} {φ : Prop} (h : φ → wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ (C ∗ D)))) :
    wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ D))) := by
  have e : (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ D)) = ⌜φ⌝ ∗ (A ∗ B ∗ (C ∗ D)) := by
    rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, sepConj_pure_left_comm]
  intro m ⟨hh, hp, hk⟩
  rw [e, pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

/-- An allocation of `n ≤ lim - top` bytes keeps the room's invariant at the new top. -/
theorem cc_room_ok_alloc {base top lim : BitVec 64} {n : Nat} (h : IbRoomOK base top lim)
    (hn : n ≤ lim.toNat - top.toNat) :
    IbRoomOK base (top + BitVec.ofNat 64 (round8 n)) lim ∧
      (top + BitVec.ofNat 64 (round8 n)).toNat = top.toNat + round8 n := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hl := lim.isLt
  have hr : top.toNat + round8 n ≤ lim.toNat := by unfold round8; lia
  have e : (top + BitVec.ofNat 64 (round8 n)).toNat = top.toNat + round8 n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : round8 n < 2 ^ 64 := by lia
    rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by lia)]
  refine ⟨⟨by rw [e]; lia, by rw [e]; lia, ?_, h4⟩, e⟩
  rw [e]; unfold round8; lia

variable [XHost] (T : TierI)

end ConLecheX86.Prove.F11.G4T.ClassesCtors
