import ConLecheX86.Prove.F11.Iota.PartsOfCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Iota.PartsOf

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota
open ConLecheX86.Prove.F11.G0 (cells32 IbOut StripOut LArgs bodyOr0)

variable [XHost] (T : TierI)

theorem ent_wp {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

/-- A callee's post with an existential first, under a WP judgement. -/
theorem po_ex {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {C : α → SepProp}
    (h : ∀ a, wpS p Q E s (Satisfies (A ∗ B ∗ (C a ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, C a) ∗ F))) := by
  intro m hm
  rw [sepExists_sepConj, sepConj_sepExists, sepConj_sepExists] at hm
  obtain ⟨h0, ⟨a, ha⟩, hk⟩ := hm
  exact h a m ⟨h0, ha, hk⟩

/-- A pure fact of the memory assertion, under a WP judgement. -/
theorem po_pure {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {φ : Prop} {P P' : SepProp} (he : P ⊢ ⌜φ⌝ ∗ P') (h : φ → wpS p Q E s (Satisfies P')) :
    wpS p Q E s (Satisfies P) := by
  intro m hm
  obtain ⟨hh, h1, h2⟩ := SepProp.Satisfies.mono he hm
  rw [pure_sepConj] at h1
  exact h h1.1 m ⟨hh, h1.2, h2⟩

/-- A pure fact first in a callee's post, under a WP judgement. -/
theorem po_pure3 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {φ : Prop} {A B C F : SepProp} (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ (C ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F))) :=
  po_pure (by rw [sepConj_assoc ⌜φ⌝, sepConj_pure_left_comm, sepConj_pure_left_comm]; exact entails_refl _) h

/-- A pure fact second in a callee's post, under a WP judgement. -/
theorem po_pure3b {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {φ : Prop} {A B X C F : SepProp} (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ ((X ∗ C) ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((X ∗ (⌜φ⌝ ∗ C)) ∗ F))) := by
  rw [sepConj_pure_left_comm]; exact po_pure3 h

/-- The room's access facts at a higher top. -/
theorem po_acc_mono {S rt rt' rl : BitVec 64} (h : IbRoomAcc S rt rl) (h1 : rt.toNat ≤ rt'.toNat)
    (h2 : rt'.toNat ≤ rl.toNat) : IbRoomAcc S rt' rl := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.within ?_⟩
  have := rt.isLt; have := rt'.isLt
  rw [BitVec.toNat_sub]; omega

omit [XHost] in
/-- The room after `n` more bytes (`n ≤ lim - top`, a multiple of 8): its invariant, and the new top without a wrap. -/
theorem room_up {b t l : BitVec 64} {n : Nat} (h : IbRoomOK b t l) (hn : n ≤ l.toNat - t.toNat) (h8 : n % 8 = 0) :
    IbRoomOK b (t + BitVec.ofNat 64 n) l ∧ (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
  have hl := l.isLt; have h2 := h.le2
  have e : (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]; omega
  exact ⟨⟨by rw [e]; have := h.le1; omega, by rw [e]; omega, by rw [e]; have := h.al_top; omega, h.al_lim⟩, e⟩

omit [XHost] in
theorem round8_le {x D : Nat} (h : x ≤ D) (h8 : D % 8 = 0) : round8 x ≤ D := by unfold round8; omega

omit [XHost] in
theorem po_cells_nil (L : BitVec 64) : IbList L (cells32 []) = emp := rfl

theorem po_end {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

end ConLecheX86.Prove.F11.Iota.PartsOf
