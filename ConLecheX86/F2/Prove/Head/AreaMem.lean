import ConLecheX86.F2.Prove.Head.Cuts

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

/-- The header's 128 bytes, word by word. -/
theorem region_header (b : BitVec 64) : memRegion b 128 =
    memRegion b 8 ∗ memRegion (b + 8#64) 8 ∗ memRegion (b + 16#64) 8 ∗ memRegion (b + 24#64) 8 ∗ memRegion (b + 32#64) 8 ∗ memRegion (b + 40#64) 8 ∗
      memRegion (b + 48#64) 8 ∗ memRegion (b + 56#64) 8 ∗ memRegion (b + 64#64) 8 ∗ memRegion (b + 72#64) 8 ∗ memRegion (b + 80#64) 8 ∗
      memRegion (b + 88#64) 8 ∗ memRegion (b + 96#64) 8 ∗ memRegion (b + 104#64) 8 ∗ memRegion (b + 112#64) 8 ∗ memRegion (b + 120#64) 8 := by
  have h0 : memRegion b 128 = memRegion b 8 ∗ memRegion (b + 8#64) 120 := memRegion_split b 8 120 (by decide)
  have h1 : memRegion (b + 8#64) 120 = memRegion (b + 8#64) 8 ∗ memRegion (b + 16#64) 112 := region_step b 8 112 (by decide)
  have h2 : memRegion (b + 16#64) 112 = memRegion (b + 16#64) 8 ∗ memRegion (b + 24#64) 104 := region_step b 16 104 (by decide)
  have h3 : memRegion (b + 24#64) 104 = memRegion (b + 24#64) 8 ∗ memRegion (b + 32#64) 96 := region_step b 24 96 (by decide)
  have h4 : memRegion (b + 32#64) 96 = memRegion (b + 32#64) 8 ∗ memRegion (b + 40#64) 88 := region_step b 32 88 (by decide)
  have h5 : memRegion (b + 40#64) 88 = memRegion (b + 40#64) 8 ∗ memRegion (b + 48#64) 80 := region_step b 40 80 (by decide)
  have h6 : memRegion (b + 48#64) 80 = memRegion (b + 48#64) 8 ∗ memRegion (b + 56#64) 72 := region_step b 48 72 (by decide)
  have h7 : memRegion (b + 56#64) 72 = memRegion (b + 56#64) 8 ∗ memRegion (b + 64#64) 64 := region_step b 56 64 (by decide)
  have h8 : memRegion (b + 64#64) 64 = memRegion (b + 64#64) 8 ∗ memRegion (b + 72#64) 56 := region_step b 64 56 (by decide)
  have h9 : memRegion (b + 72#64) 56 = memRegion (b + 72#64) 8 ∗ memRegion (b + 80#64) 48 := region_step b 72 48 (by decide)
  have h10 : memRegion (b + 80#64) 48 = memRegion (b + 80#64) 8 ∗ memRegion (b + 88#64) 40 := region_step b 80 40 (by decide)
  have h11 : memRegion (b + 88#64) 40 = memRegion (b + 88#64) 8 ∗ memRegion (b + 96#64) 32 := region_step b 88 32 (by decide)
  have h12 : memRegion (b + 96#64) 32 = memRegion (b + 96#64) 8 ∗ memRegion (b + 104#64) 24 := region_step b 96 24 (by decide)
  have h13 : memRegion (b + 104#64) 24 = memRegion (b + 104#64) 8 ∗ memRegion (b + 112#64) 16 := region_step b 104 16 (by decide)
  have h14 : memRegion (b + 112#64) 16 = memRegion (b + 112#64) 8 ∗ memRegion (b + 120#64) 8 := region_step b 112 8 (by decide)
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

/-- **The bytes of an area**: the header, the slots' words, the records'. -/
theorem region_split3 (b : BitVec 64) : memRegion b 24880 = memRegion b 128 ∗ memRegion (b + 128#64) (4 * 2048) ∗ memRegion (b + 8320#64) (4 * 4140) := by
  have h0 := memRegion_split b 128 (4 * 2048 + 4 * 4140) (by decide)
  rw [show 128 + (4 * 2048 + 4 * 4140) = 24880 from rfl] at h0
  rw [h0, memRegion_split _ (4 * 2048) (4 * 4140) (by decide), BitVec.add_assoc]
  rfl

/-- **An area given back.** -/
theorem area_region {b : BitVec 64} {w : HW} {A : Area} (h1 : A.hp.length = 2048) (h2 : A.rc.length = 4140) : HwC b w ∗ AreaC b A ⊢ memRegion b 24880 := by
  rw [region_split3, region_header]
  have e1 := words_region A.hp (b + 128#64) (by rw [h1]; decide)
  have e2 := words_region A.rc (b + 8320#64) (by rw [h2]; decide)
  rw [h1] at e1; rw [h2] at e2
  refine sepConj_mono ?_ (sepConj_mono e1 e2)
  unfold HwC
  iterate 15 refine sepConj_mono (pointsTo64_memRegion _ _) ?_
  exact pointsTo64_memRegion _ _

/-- **An area taken**: its words are what stands there. -/
theorem region_area (b : BitVec 64) : memRegion b 24880 ⊢ ∃∗ w : HW, ∃∗ A : Area, ⌜A.hp.length = 2048 ∧ A.rc.length = 4140 ∧ A.nx = Area.recLo⌝ ∗ (HwC b w ∗ AreaC b A) := by
  rw [region_split3, region_header]
  refine entails_trans (sepConj_mono_right (sepConj_mono (region_words 2048 _ (by decide)) (region_words 4140 _ (by decide)))) ?_
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  intro h hh
  obtain ⟨rc, hp, rk, u, mode, w96, w88, w80, w72, l, nt, c, nx, sb, i, sn, want, d, hh⟩ := hh
  have e : ∀ (H P Q : SepProp) (x y : Prop), H ∗ ((⌜x⌝ ∗ P) ∗ (⌜y⌝ ∗ Q)) = ⌜x⌝ ∗ (⌜y⌝ ∗ (H ∗ (P ∗ Q))) := by intro H P Q x y; ac_rfl
  dsimp only at hh
  rw [e, pure_sepConj, pure_sepConj] at hh
  obtain ⟨h1, h2, hh⟩ := hh
  refine ⟨⟨d, want, sn, i, sb, nx, c, nt, l, w72, w80, w88, w96, mode, u, rk⟩, ⟨hp, rc, Area.recLo⟩, ?_⟩
  dsimp only
  rw [pure_sepConj]
  exact ⟨⟨h1, h2, rfl⟩, hh⟩

end ConLecheX86.F2.Prove.Head
