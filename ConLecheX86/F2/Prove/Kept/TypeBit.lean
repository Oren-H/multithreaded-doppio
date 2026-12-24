import ConLecheX86.F2.Prove.Kept.SideViewPut
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Store.WordsAt
import X86WP

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.TypeBit

theorem setBit_length (bs : List (BitVec 32)) (h : Nat) : (setBit bs h).length = bs.length := by
  unfold setBit; exact List.length_set

theorem bits255 (m : Nat) : (255#32).getLsbD m = decide (m < 8) := by
  rw [show (255#32) = BitVec.ofNat 32 (2 ^ 8 - 1) from rfl, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases h : m < 8
  · simp [h, show m < 32 by lia]
  · simp [h]

theorem byteOf_put (w : BitVec 32) (b : BitVec 8) {i j k : Nat} (hi : i < 4) (hk : k < 8) : (byteOf (putByte w j b) i).getLsbD k =
    ((w.getLsbD (8 * i + k) && !(!decide (8 * i + k < 8 * j) && decide (8 * i + k - 8 * j < 8))) || (!decide (8 * i + k < 8 * j) && b.getLsbD (8 * i + k - 8 * j))) := by
  have h32 : 8 * i + k < 32 := by lia
  have h32' : 8 * i + k - 8 * j < 32 := by lia
  simp only [byteOf, putByte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, bits255,
    h32, h32', hk, decide_true, Bool.true_and]

theorem byteOf_put_self (w : BitVec 32) (b : BitVec 8) {j : Nat} (hj : j < 4) : byteOf (putByte w j b) j = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [byteOf_put w b hj hk, Nat.add_sub_cancel_left]
  simp [hk, show ¬ 8 * j + k < 8 * j by lia]

theorem byteOf_put_ne (w : BitVec 32) (b : BitVec 8) {i j : Nat} (hi : i < 4) (h : i ≠ j) : byteOf (putByte w j b) i = byteOf w i := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [byteOf_put w b hi hk, byteOf, BitVec.getLsbD_extractLsb', decide_eq_true hk, Bool.true_and]
  by_cases hlt : 8 * i + k < 8 * j
  · simp [hlt]
  · have hm : 8 ≤ 8 * i + k - 8 * j := by lia
    simp [hlt, BitVec.getLsbD_of_ge b _ hm, Nat.not_lt.2 hm]

theorem setBit_self {bs : List (BitVec 32)} {h : Nat} (hh : h / 64 < bs.length) : bitAt (setBit bs h) h = true := by
  unfold bitAt setBit
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hh, Option.getD_some, byteOf_put_self _ _ (Nat.mod_lt _ (by decide))]
  decide

theorem setBit_keep {bs : List (BitVec 32)} {h g : Nat} (hg : bitAt bs g = true) : bitAt (setBit bs h) g = true := by
  unfold bitAt setBit at *
  rcases Nat.lt_or_ge (h / 64) bs.length with hh | hh
  · by_cases e : h / 64 = g / 64
    · rw [e] at hh ⊢
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hh, Option.getD_some]
      by_cases e2 : g / 16 % 4 = h / 16 % 4
      · rw [e2, byteOf_put_self _ _ (Nat.mod_lt _ (by decide))]; decide
      · rw [byteOf_put_ne _ _ (Nat.mod_lt _ (by decide)) e2]; exact hg
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne e, ← List.getD_eq_getElem?_getD]; exact hg
  · rw [List.set_eq_of_length_le hh]; exact hg

theorem _root_.ConLecheX86.Prove.Store.T1OK.miss {t : SideImg} (ht : T1OK t) {h : Nat} (hc : bitAt t.bits h = false) :
    (SX t).find h = none := by
  apply XImg.find_none_of_stop
  exact Classical.byContradiction fun hz => by
    obtain ⟨ds, hds, hw, hor, -⟩ := SideViewPut.stop_path ht.toSideOK h
    have hlt : (SX t).stop h < t.slots.length := by rw [ht.len]; exact XImg.stop_lt (SX t) h
    have hk : t.key ((SX t).stop h) = h := by
      rw [SideViewPut.key_lo]; exact hor.resolve_left hz
    have := ht.bits _ hlt hz
    rw [hk, hc] at this; cases this

theorem _root_.ConLecheX86.Prove.Store.T1OK.put {m : SideImg} (hb : T1OK m) {h v : Nat} (hh : h < 2 ^ 32) (hs : SideOK (sidePut m h v)) :
    T1OK (sidePut m h v) := by
  have hlt : h / 64 < m.bits.length := by rw [hb.bitLen]; unfold bitWords; lia
  have key : ∀ (c : Nat), ∀ i, i < ({ m with slots := m.slots.set ((SX m).stop h) (sideWord h v), count := c, bits := setBit m.bits h } : SideImg).slots.length →
      ({ m with slots := m.slots.set ((SX m).stop h) (sideWord h v), count := c, bits := setBit m.bits h } : SideImg).slot i ≠ 0#64 →
      bitAt (setBit m.bits h) (({ m with slots := m.slots.set ((SX m).stop h) (sideWord h v), count := c, bits := setBit m.bits h } : SideImg).key i) = true := by
    intro c i hi hz
    have hi' : i < m.slots.length := by simpa using hi
    by_cases e : (SX m).stop h = i
    · have hk : SideImg.key { m with slots := m.slots.set ((SX m).stop h) (sideWord h v), count := c, bits := setBit m.bits h } i = h := by
        unfold SideImg.key SideImg.slot
        simp only [e]
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hi', Option.getD_some]
        unfold sideWord
        rw [BitVec.toNat_ofNat]
        have := Nat.mod_lt v (by decide : 0 < 2 ^ 32)
        lia
      rw [hk]; exact setBit_self hlt
    · have hsl : SideImg.slot { m with slots := m.slots.set ((SX m).stop h) (sideWord h v), count := c, bits := setBit m.bits h } i = m.slot i := by
        unfold SideImg.slot
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne e, ← List.getD_eq_getElem?_getD]
      unfold SideImg.key
      rw [hsl]
      rw [hsl] at hz
      exact setBit_keep (hb.bits i hi' hz)
  unfold sidePut at hs ⊢
  split at hs
  · rename_i hz
    rw [if_pos hz]
    exact ⟨hs, hb.ord, (setBit_length _ _).trans hb.bitLen, key m.count⟩
  · rename_i hz
    rw [if_neg hz]
    split at hs
    · rename_i hc
      rw [if_pos hc]
      exact ⟨hs, hb.ord, (setBit_length _ _).trans hb.bitLen, key (m.count + 1)⟩
    · rename_i hc
      rw [if_neg hc]; exact hb

theorem _root_.ConLecheX86.Prove.Store.T1OK.empty {t : SideImg} (hs : SideOK t) (hsh : t.ord = some ConLecheX86.Prove.Kept.Path.turn1) (hl : t.bits.length = bitWords)
    (hz : ∀ i, i < t.slots.length → t.slot i = 0#64) : T1OK t :=
  ⟨hs, hsh, hl, fun i hi h => absurd (hz i hi) h⟩

abbrev bitEa (B r : BitVec 64) : BitVec 64 := B + BitVec.setWidth 64 (BitVec.setWidth 32 r >>> 4) - 268435456#64

theorem bitEa_eq {B r : BitVec 64} {h : Nat} (hr : r.toNat = h) (hh : h < 2 ^ 32) :
    bitEa B r = B - 268435456#64 + BitVec.ofNat 64 (4 * (h / 64)) + BitVec.ofNat 64 (h / 16 % 4) := by
  have hi : BitVec.setWidth 64 (BitVec.setWidth 32 r >>> 4) = BitVec.ofNat 64 (4 * (h / 64)) + BitVec.ofNat 64 (h / 16 % 4) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, BitVec.toNat_ofNat, hr]
    lia
  unfold bitEa
  rw [hi, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc B, BitVec.add_comm _ (-268435456#64), ← BitVec.add_assoc, ← BitVec.add_assoc]

theorem word_byte (a : BitVec 64) (w : BitVec 32) {j : Nat} (hj : j < 4) :
    ∃ H : SepProp, (a ↦₃₂ w) = ((a + BitVec.ofNat 64 j) ↦₈ byteOf w j) ∗ H ∧ ∀ b, ((a + BitVec.ofNat 64 j) ↦₈ b) ∗ H = (a ↦₃₂ putByte w j b) := by
  have e : ∀ (b : BitVec 8) (i : Nat), i < 4 → (putByte w j b).extractLsb' (8 * i) 8 = if i = j then b else byteOf w i := by
    intro b i hi
    by_cases h : i = j
    · subst h; rw [if_pos rfl]; exact byteOf_put_self w b hj
    · rw [if_neg h]; exact byteOf_put_ne w b hi h
  have hw : ∀ v : BitVec 32, (a ↦₃₂ v) = ((a + 0#64) ↦₈ v.extractLsb' (8 * 0) 8) ∗ ((a + 1#64) ↦₈ v.extractLsb' (8 * 1) 8) ∗ ((a + 2#64) ↦₈ v.extractLsb' (8 * 2) 8) ∗
      ((a + 3#64) ↦₈ v.extractLsb' (8 * 3) 8) := fun v => rfl
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by lia
  · exact ⟨_, hw w, fun b => by rw [hw (putByte w 0 b), e b 0 (by decide), e b 1 (by decide), e b 2 (by decide), e b 3 (by decide)]; rfl⟩
  · exact ⟨_, by rw [hw w, sepConj_left_comm]; rfl, fun b => by rw [hw (putByte w 1 b), e b 0 (by decide), e b 1 (by decide), e b 2 (by decide), e b 3 (by decide), sepConj_left_comm]; rfl⟩
  · refine ⟨((a + 0#64) ↦₈ w.extractLsb' (8 * 0) 8) ∗ ((a + 1#64) ↦₈ w.extractLsb' (8 * 1) 8) ∗ ((a + 3#64) ↦₈ w.extractLsb' (8 * 3) 8), ?_, fun b => ?_⟩
    · rw [hw w]; show _ = ((a + 2#64) ↦₈ w.extractLsb' (8 * 2) 8) ∗ _; ac_rfl
    · rw [hw (putByte w 2 b), e b 0 (by decide), e b 1 (by decide), e b 2 (by decide), e b 3 (by decide)]
      show ((a + 2#64) ↦₈ b) ∗ (((a + 0#64) ↦₈ byteOf w 0) ∗ ((a + 1#64) ↦₈ byteOf w 1) ∗ ((a + 3#64) ↦₈ byteOf w 3)) =
        ((a + 0#64) ↦₈ byteOf w 0) ∗ ((a + 1#64) ↦₈ byteOf w 1) ∗ ((a + 2#64) ↦₈ b) ∗ ((a + 3#64) ↦₈ byteOf w 3)
      ac_rfl
  · refine ⟨((a + 0#64) ↦₈ w.extractLsb' (8 * 0) 8) ∗ ((a + 1#64) ↦₈ w.extractLsb' (8 * 1) 8) ∗ ((a + 2#64) ↦₈ w.extractLsb' (8 * 2) 8), ?_, fun b => ?_⟩
    · rw [hw w]; show _ = ((a + 3#64) ↦₈ w.extractLsb' (8 * 3) 8) ∗ _; ac_rfl
    · rw [hw (putByte w 3 b), e b 0 (by decide), e b 1 (by decide), e b 2 (by decide), e b 3 (by decide)]
      show ((a + 3#64) ↦₈ b) ∗ (((a + 0#64) ↦₈ byteOf w 0) ∗ ((a + 1#64) ↦₈ byteOf w 1) ∗ ((a + 2#64) ↦₈ byteOf w 2)) =
        ((a + 0#64) ↦₈ byteOf w 0) ∗ ((a + 1#64) ↦₈ byteOf w 1) ∗ ((a + 2#64) ↦₈ byteOf w 2) ∗ ((a + 3#64) ↦₈ b)
      ac_rfl

theorem bit_cell {B r : BitVec 64} {h : Nat} {bs : List (BitVec 32)} (hr : r.toNat = h) (hh : h < 2 ^ 32) (hl : bs.length = bitWords) :
    ∃ H : SepProp, X86WP.Heap.pointsToWords32 (B - 268435456#64) bs = (bitEa B r ↦₈ byteOf (bs.getD (h / 64) 0#32) (h / 16 % 4)) ∗ H ∧
      ∀ b, (bitEa B r ↦₈ b) ∗ H = X86WP.Heap.pointsToWords32 (B - 268435456#64) (bs.set (h / 64) (putByte (bs.getD (h / 64) 0#32) (h / 16 % 4) b)) := by
  have hj : h / 64 < bs.length := by rw [hl]; unfold bitWords; lia
  obtain ⟨H, h1, h2⟩ := word_byte (B - 268435456#64 + BitVec.ofNat 64 (4 * (h / 64))) (bs.getD (h / 64) 0#32) (Nat.mod_lt (h / 16) (by decide : 0 < 4))
  exact ⟨_, by rw [WordList.words32_cell (B - 268435456#64) bs (h / 64) hj, h1, bitEa_eq hr hh, sepConj_assoc],
    fun b => by rw [bitEa_eq hr hh, ← sepConj_assoc, h2 b]; exact WordList.words32_cell_set (B - 268435456#64) bs (h / 64) hj _⟩

theorem bit_wr [XHost] {B r : BitVec 64} {h : Nat} (hr : r.toNat = h) (hh : h < 2 ^ 32) (hw : WrOK (B - 268435456#64) (4 * bitWords)) :
    WrOK (bitEa B r) 1 := by
  rw [bitEa_eq hr hh, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact hw.sub _ 1 (by unfold bitWords; lia)

theorem bit_rd [XHost] {B r : BitVec 64} {h : Nat} (hr : r.toNat = h) (hh : h < 2 ^ 32) (hw : RdOK (B - 268435456#64) (4 * bitWords)) :
    RdOK (bitEa B r) 1 := by
  rw [bitEa_eq hr hh, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact hw.sub _ 1 (by unfold bitWords; lia)

theorem bit_clear {h : Nat} {bs : List (BitVec 32)} (hc : byteOf (bs.getD (h / 64) 0#32) (h / 16 % 4) = 0#8) : bitAt bs h = false := by
  unfold bitAt; rw [hc]; rfl

end ConLecheX86.F2.Prove.Kept.TypeBit
