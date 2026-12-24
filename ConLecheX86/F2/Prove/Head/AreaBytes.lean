import ConLecheX86.F2.Prove.Head.AreaC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model
open ConLecheX86.Link.Head

namespace ConLecheX86.F2.Prove.Head

theorem bytesW32_surj (bs : List (BitVec 8)) (hl : bs.length = 4) : ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

theorem region_four (a : BitVec 64) : memRegion a 4 = (∃∗ v : BitVec 32, a ↦₃₂ v) := by
  rw [memRegion_eq_bytes (by decide)]
  ext h
  constructor
  · rintro ⟨bs, hb⟩
    dsimp only at hb
    rw [pure_sepConj] at hb
    obtain ⟨v, hv⟩ := bytesW32_surj bs hb.1
    refine ⟨v, ?_⟩
    show (a ↦₃₂ v).holds h
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e, hv]; exact hb.2
  · rintro ⟨v, hv⟩
    refine ⟨bytesW .W32 v, ?_⟩
    dsimp only at hv ⊢
    rw [pure_sepConj]
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e] at hv
    exact ⟨bytesW_length .W32 v, hv⟩

/-- `4 k` bytes are `k` words of 32 bits. -/
theorem region_words : ∀ (k : Nat) (a : BitVec 64), 4 * k ≤ 2 ^ 64 →
    memRegion a (4 * k) ⊢ ∃∗ ws : List (BitVec 32), ⌜ws.length = k⌝ ∗ pointsToWords32 a ws
  | 0, a, _ => by
    rw [Nat.mul_zero, memRegion_zero]
    exact Entails.sepExists_right [] (pure_intro rfl)
  | k + 1, a, hk => by
    rw [show 4 * (k + 1) = 4 + 4 * k by omega, memRegion_split a 4 (4 * k) (by omega), region_four]
    refine entails_trans (sepConj_mono_right (region_words k _ (by omega))) ?_
    rw [sepExists_sepConj_left]
    refine Entails.sepExists_elim fun v => ?_
    rw [sepExists_sepConj_right]
    refine Entails.sepExists_elim fun ws => ?_
    refine Entails.sepExists_right (v :: ws) ?_
    rw [sepConj_pure_left_comm]
    refine pure_elim fun hl => ?_
    rw [pointsToWords32_cons]
    exact pure_intro (by simp [hl])

theorem words_region : ∀ (ws : List (BitVec 32)) (a : BitVec 64), 4 * ws.length ≤ 2 ^ 64 → pointsToWords32 a ws ⊢ memRegion a (4 * ws.length)
  | [], a, _ => by
    rw [pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | v :: ws, a, hk => by
    rw [pointsToWords32_cons, List.length_cons, show 4 * (ws.length + 1) = 4 + 4 * ws.length by omega,
      memRegion_split a 4 (4 * ws.length) (by simp at hk; omega), region_four]
    refine sepConj_mono (Entails.sepExists_intro (P := fun v => a ↦₃₂ v) v) ?_
    exact words_region ws _ (by simp at hk; omega)

/-- One word more of a region. -/
theorem region_step (b : BitVec 64) (i k : Nat) (h : 8 + k ≤ 2 ^ 64) :
    memRegion (b + BitVec.ofNat 64 i) (8 + k) = memRegion (b + BitVec.ofNat 64 i) 8 ∗ memRegion (b + BitVec.ofNat 64 (i + 8)) k := by
  rw [memRegion_split _ 8 k h, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-- The bytes behind the header: the slots' and the records'. -/
def AreaB (b : BitVec 64) : SepProp := memRegion (b + 128#64) (4 * 2048) ∗ memRegion (b + 8320#64) (4 * 4140)

/-- **An area's words are its bytes.** -/
theorem area_bytes {b : BitVec 64} {A : Area} (h1 : A.hp.length = 2048) (h2 : A.rc.length = 4140) : AreaC b A ⊢ AreaB b := by
  have e1 := words_region A.hp (b + 128#64) (by rw [h1]; decide)
  have e2 := words_region A.rc (b + 8320#64) (by rw [h2]; decide)
  rw [h1] at e1; rw [h2] at e2
  exact sepConj_mono e1 e2

/-- **The bytes are some area's words**; the number of the next record is free. -/
theorem bytes_area (b : BitVec 64) (nx : Nat) : AreaB b ⊢ ∃∗ A : Area, ⌜A.hp.length = 2048 ∧ A.rc.length = 4140 ∧ A.nx = nx⌝ ∗ AreaC b A := by
  refine entails_trans (sepConj_mono (region_words 2048 _ (by decide)) (region_words 4140 _ (by decide))) ?_
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  intro h hh
  obtain ⟨rc, hp, hh⟩ := hh
  have e : ∀ (P Q : SepProp) (x y : Prop), (⌜x⌝ ∗ P) ∗ (⌜y⌝ ∗ Q) = ⌜x⌝ ∗ (⌜y⌝ ∗ (P ∗ Q)) := by intro P Q x y; ac_rfl
  dsimp only at hh
  rw [e, pure_sepConj, pure_sepConj] at hh
  obtain ⟨h1, h2, hh⟩ := hh
  refine ⟨⟨hp, rc, nx⟩, ?_⟩
  dsimp only
  rw [pure_sepConj]
  exact ⟨⟨h1, h2, rfl⟩, hh⟩

/-- **What a run keeps of its area for a question, and what it gives back**: the first eight bytes behind the header, and the rest. -/
theorem areaB_back (b : BitVec 64) : AreaB b = memRegion (b + 128#64) 8 ∗ memRegion (b + 136#64) 24744 := by
  have h1 := memRegion_split (b + 128#64) (4 * 2048) (4 * 4140) (by decide)
  have h2 := memRegion_split (b + 128#64) 8 24744 (by decide)
  rw [BitVec.add_assoc] at h1 h2
  exact h1.symm.trans h2

end ConLecheX86.F2.Prove.Head
