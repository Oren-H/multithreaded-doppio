import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierCall
import X86WP.Heap.Extra
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.Blk.RbHeap
open_if_ns ConLecheX86.Prove.F11.Blk.RbHeap ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

theorem bytesW_W32_surj (bs : List (BitVec 8)) (hl : bs.length = 4) :
    ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

/-- Four owned bytes are one 32-bit cell. -/
theorem memRegion_four (a : BitVec 64) : memRegion a 4 ⊢ ∃∗ v : BitVec 32, a ↦₃₂ v := by
  rw [memRegion_eq_bytes (by decide)]
  rintro h ⟨bs, hb⟩
  dsimp only at hb
  rw [pure_sepConj] at hb
  obtain ⟨v, hv⟩ := bytesW_W32_surj bs hb.1
  refine ⟨v, ?_⟩
  show (a ↦₃₂ v).holds h
  have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
  rw [e, hv]; exact hb.2

/-- `4 k` owned bytes are `k` 32-bit cells. -/
theorem region_words32 (a : BitVec 64) (k : Nat) (hk : 4 * k ≤ 2 ^ 64) :
    memRegion a (4 * k) ⊢ ∃∗ ws : List (BitVec 32), ⌜ws.length = k⌝ ∗ X86WP.Heap.pointsToWords32 a ws := by
  induction k generalizing a with
  | zero =>
    rw [Nat.mul_zero, memRegion_zero]
    exact entails_trans (pure_intro (P := emp) (rfl : ([] : List (BitVec 32)).length = 0))
      (sepExists_intro (P := fun ws => ⌜ws.length = 0⌝ ∗ X86WP.Heap.pointsToWords32 a ws) [])
  | succ k ih =>
    rw [show 4 * (k + 1) = 4 + 4 * k by omega, memRegion_split a 4 (4 * k) (by omega)]
    refine entails_trans (sepConj_mono (memRegion_four a) (ih (a + BitVec.ofNat 64 4) (by omega))) ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun v => ?_
    rw [sepConj_sepExists]
    refine sepExists_elim fun ws => ?_
    refine entails_trans ?_ (sepExists_intro (P := fun ws => ⌜ws.length = k + 1⌝ ∗
      X86WP.Heap.pointsToWords32 a ws) (v :: ws))
    rw [sepConj_left_comm]
    refine pure_elim fun hl => ?_
    refine entails_trans ?_ (pure_intro (by simp [hl]))
    exact entails_refl _

/-- Eight owned bytes are a word. -/
theorem region8_word (a : BitVec 64) : memRegion a 8 ⊢ ∃∗ w : BitVec 64, (a ↦₆₄ w) := by
  rw [memRegion_eight]; exact entails_refl _

/-- `8 n` owned bytes are `n` words. -/
theorem region_words (a : BitVec 64) (n : Nat) (hn : 8 * n ≤ 2 ^ 64) :
    memRegion a (8 * n) ⊢ ∃∗ ws : List (BitVec 64), ⌜ws.length = n⌝ ∗ (a ↦₆₄* ws) := by
  induction n generalizing a with
  | zero =>
    intro h hh
    refine ⟨[], ?_⟩
    dsimp only
    rw [pure_sepConj]
    refine ⟨rfl, ?_⟩
    rw [pointsToWords64_nil]
    rw [Nat.mul_zero, memRegion_zero] at hh
    exact hh
  | succ n ih =>
    rw [show 8 * (n + 1) = 8 + 8 * n by omega, memRegion_split a 8 _ (by omega)]
    intro h hh
    obtain ⟨h1, h2, hd, rfl, h1p, h2p⟩ := hh
    obtain ⟨w, hw⟩ := region8_word a h1 h1p
    obtain ⟨ws, hws⟩ := ih (a + BitVec.ofNat 64 8) (by omega) h2 h2p
    dsimp only at hws
    rw [pure_sepConj] at hws
    refine ⟨w :: ws, ?_⟩
    dsimp only
    rw [pure_sepConj]
    refine ⟨by simp [hws.1], ?_⟩
    rw [pointsToWords64_cons]
    exact ⟨h1, h2, hd, rfl, hw, hws.2⟩

/-- A callee whose model is `pure ()` leaves the model state as it was. -/
theorem pure_ok' {v : Unit} {σ σ' : RState} (h : (pure () : RM Unit) σ = .ok (v, σ')) : σ' = σ := by
  change Except.ok ((), σ) = Except.ok (v, σ') at h
  cases h; rfl

theorem sat_pure_in4 {φ : Prop} {A B C D E G F : SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ C ∗ (D ∗ (⌜φ⌝ ∗ E)) ∗ G ∗ F) : φ ∧ m ⊨ A ∗ B ∗ C ∗ (D ∗ E) ∗ G ∗ F := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepConj_pure_left_comm D, sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm C, sepConj_pure_left_comm B,
    sepConj_pure_left_comm A, pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hk⟩

/-- The pure part of a callee's out (`IAt`'s fourth component `xc ∗ (⌜φ⌝ ∗ E)`), taken into the context. -/
theorem wpS_pure_in4 [XHost] {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B C D E' G F : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ C ∗ (D ∗ E') ∗ G ∗ F))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ C ∗ (D ∗ (⌜φ⌝ ∗ E')) ∗ G ∗ F)) :=
  fun m hm => let ⟨hφ, hm'⟩ := sat_pure_in4 hm; h hφ m hm'

/-- Any heap and the caller's frame at a give-up. -/
theorem any_frame {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

/-- **Owned bytes as words, for the stores**: `8 n` bytes split off the memory become `n` words, contents any. -/
theorem wpS_words [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F : SepProp} {a : BitVec 64} {n : Nat}
    (he : P ⊢ memRegion a (8 * n) ∗ F) (hn : 8 * n ≤ 2 ^ 64)
    (h : ∀ ws : List (BitVec 64), ws.length = n → wpS p Q E s (Satisfies ((a ↦₆₄* ws) ∗ F))) :
    wpS p Q E s (Satisfies P) := by
  intro m hm
  have hm' := Satisfies.mono (entails_trans he (sepConj_mono_left (region_words a n hn))) hm
  obtain ⟨hh, ⟨h1, h2, hd, rfl, ⟨ws, hws⟩, hF⟩, hk⟩ := hm'
  dsimp only at hws
  rw [pure_sepConj] at hws
  exact h ws hws.1 m ⟨_, ⟨h1, h2, hd, rfl, hws.2, hF⟩, hk⟩

/-- `wpS_words` for the 72 bytes of a SHAPE header, the nine words named. -/
theorem wpS_words9 [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F : SepProp} {a : BitVec 64}
    (he : P ⊢ memRegion a 72 ∗ F)
    (h : ∀ w0 w1 w2 w3 w4 w5 w6 w7 w8 : BitVec 64,
      wpS p Q E s (Satisfies ((a ↦₆₄* [w0, w1, w2, w3, w4, w5, w6, w7, w8]) ∗ F))) :
    wpS p Q E s (Satisfies P) :=
  wpS_words (n := 9) he (by decide) (fun ws hws => match ws, hws with
    | [w0, w1, w2, w3, w4, w5, w6, w7, w8], _ => h w0 w1 w2 w3 w4 w5 w6 w7 w8)

/-- **Owned bytes as 32-bit cells**: `4 k` bytes split off the memory become `k` cells, contents any. -/
theorem wpS_words32 [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F : SepProp} {a : BitVec 64} {k : Nat}
    (he : P ⊢ memRegion a (4 * k) ∗ F) (hk : 4 * k ≤ 2 ^ 64)
    (h : ∀ ws : List (BitVec 32), ws.length = k →
      wpS p Q E s (Satisfies (X86WP.Heap.pointsToWords32 a ws ∗ F))) :
    wpS p Q E s (Satisfies P) := by
  intro m hm
  have hm' := Satisfies.mono (entails_trans he (sepConj_mono_left (region_words32 a k hk))) hm
  obtain ⟨hh, ⟨h1, h2, hd, rfl, ⟨ws, hws⟩, hF⟩, hk⟩ := hm'
  dsimp only at hws
  rw [pure_sepConj] at hws
  exact h ws hws.1 m ⟨_, ⟨h1, h2, hd, rfl, hws.2, hF⟩, hk⟩

/-! ## A word after the two 32-bit stores `movl u, 0(..)`, `movl v, 4(..)` -/

theorem lo_putW2 (w : BitVec 64) (u v : BitVec 32) :
    (putW (putW w 0 .W32 u) 4 .W32 v).toNat % 2 ^ 32 = u.toNat := by
  have h1 := toNat_putW w 0 .W32 u (by decide)
  have h2 := toNat_putW (putW w 0 .W32 u) 4 .W32 v (by decide)
  have hu := u.isLt
  have hv := v.isLt
  have hw := w.isLt
  simp only [Width.bytes, Nat.reduceMul, Nat.reducePow, Nat.reduceAdd, Nat.mul_zero, Nat.pow_zero,
    Nat.mod_one, Nat.zero_add, Nat.mul_one] at h1 h2
  rw [h2]
  omega

theorem hi_putW2 (w : BitVec 64) (u v : BitVec 32) :
    (putW (putW w 0 .W32 u) 4 .W32 v).toNat / 2 ^ 32 = v.toNat := by
  have h1 := toNat_putW w 0 .W32 u (by decide)
  have h2 := toNat_putW (putW w 0 .W32 u) 4 .W32 v (by decide)
  have hu := u.isLt
  have hv := v.isLt
  have hw := w.isLt
  have hy := (putW w 0 Width.W32 u).isLt
  simp only [Width.bytes, Nat.reduceMul, Nat.reducePow, Nat.reduceAdd, Nat.mul_zero, Nat.pow_zero,
    Nat.mod_one, Nat.zero_add, Nat.mul_one] at h1 h2
  rw [h2]
  omega

/-- `lo32` of such a word. -/
theorem lo32_putW2 (w : BitVec 64) (u v : BitVec 32) :
    (BitVec.setWidth 32 (putW (putW w 0 .W32 u) 4 .W32 v)).toNat = u.toNat := by
  rw [BitVec.toNat_setWidth]; exact lo_putW2 w u v

/-- `hi32` of such a word. -/
theorem hi32_putW2 (w : BitVec 64) (u v : BitVec 32) :
    (BitVec.setWidth 32 (putW (putW w 0 .W32 u) 4 .W32 v >>> 32)).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hi_putW2]
  exact Nat.mod_eq_of_lt v.isLt

end ConLecheX86.F2.Prove.F11.Blk.RbHeap
