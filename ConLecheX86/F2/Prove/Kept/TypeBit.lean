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

theorem setBit_self {bs : List (BitVec 32)} {h : Nat} (hh : h / 64 < bs.length) : bitAt (setBit bs h) h = true := by
  unfold bitAt setBit
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hh, Option.getD_some, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have : h / 2 % 32 < 32 := Nat.mod_lt _ (by decide)
  simp [this]

theorem setBit_keep {bs : List (BitVec 32)} {h g : Nat} (hg : bitAt bs g = true) : bitAt (setBit bs h) g = true := by
  unfold bitAt setBit at *
  rcases Nat.lt_or_ge (h / 64) bs.length with hh | hh
  · by_cases e : h / 64 = g / 64
    · rw [e] at hh ⊢
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hh, Option.getD_some, BitVec.getLsbD_or, hg, Bool.true_or]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne e, ← List.getD_eq_getElem?_getD]; exact hg
  · rw [List.set_eq_of_length_le hh]; exact hg

/-- **A clear bit: the table does not hold the handle.** -/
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

/-- **A put that sets the bit keeps the clause.** -/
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

/-- An empty table: any bits. -/
theorem _root_.ConLecheX86.Prove.Store.T1OK.empty {t : SideImg} (hs : SideOK t) (hsh : t.ord = some ConLecheX86.Prove.Kept.Path.turn1) (hl : t.bits.length = bitWords)
    (hz : ∀ i, i < t.slots.length → t.slot i = 0#64) : T1OK t :=
  ⟨hs, hsh, hl, fun i hi h => absurd (hz i hi) h⟩

/-- **The text's question**: the dword shifted right by the bit's number (the low five bits of `h >> 1`), its low bit. -/
theorem bitAt_test (bs : List (BitVec 32)) (h : Nat) :
    ((bs.getD (h / 64) 0#32) >>> (h / 2 % 32)).getLsbD 0 = bitAt bs h := by
  unfold bitAt
  rw [BitVec.getLsbD_ushiftRight, Nat.add_zero]

/-- The dword's number as the text computes it: `movl %edi, %eax; shrl $6, %eax`. -/
theorem bit_ix {r : BitVec 64} {h : Nat} (hr : r.toNat = h) (hh : h < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r >>> 6)).toNat = h / 64 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hr]
  lia

/-- The address of the handle's dword as the text names it: `-268435456(%r15,%rax,4)`. -/
abbrev bitEa (B r : BitVec 64) : BitVec 64 := B + BitVec.setWidth 64 (BitVec.setWidth 32 r >>> 6) * 4#64 - 268435456#64

theorem bitEa_eq {B r : BitVec 64} {h : Nat} (hr : r.toNat = h) (hh : h < 2 ^ 32) :
    bitEa B r = B - 268435456#64 + BitVec.ofNat 64 (4 * (h / 64)) := by
  have hi : BitVec.setWidth 64 (BitVec.setWidth 32 r >>> 6) = BitVec.ofNat 64 (h / 64) := by
    rw [← bit_ix hr hh, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e1 : BitVec.ofNat 64 (h / 64) * 4#64 = BitVec.ofNat 64 (4 * (h / 64)) := by rw [Nat.mul_comm, BitVec.ofNat_mul]
  unfold bitEa
  rw [hi, e1, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (4 * (h / 64))), ← BitVec.add_assoc]

/-- **The handle's dword taken out of the bits**, and what is left; any dword put back there gives the bits with it. -/
theorem bit_cell {B r : BitVec 64} {h : Nat} {bs : List (BitVec 32)} (hr : r.toNat = h) (hh : h < 2 ^ 32) (hl : bs.length = bitWords) :
    ∃ H : SepProp, X86WP.Heap.pointsToWords32 (B - 268435456#64) bs = (bitEa B r ↦₃₂ bs.getD (h / 64) 0#32) ∗ H ∧
      ∀ v, (bitEa B r ↦₃₂ v) ∗ H = X86WP.Heap.pointsToWords32 (B - 268435456#64) (bs.set (h / 64) v) := by
  have hj : h / 64 < bs.length := by rw [hl]; unfold bitWords; lia
  exact ⟨_, by rw [WordList.words32_cell (B - 268435456#64) bs (h / 64) hj, ← bitEa_eq hr hh],
    fun v => by rw [bitEa_eq hr hh]; exact WordList.words32_cell_set (B - 268435456#64) bs (h / 64) hj v⟩

/-- The dword may be written. -/
theorem bit_wr [XHost] {B r : BitVec 64} {h : Nat} (hr : r.toNat = h) (hh : h < 2 ^ 32) (hw : WrOK (B - 268435456#64) (4 * bitWords)) :
    WrOK (bitEa B r) 4 := by
  rw [bitEa_eq hr hh]
  exact hw.sub _ 4 (by unfold bitWords; lia)

/-- The dword may be read. -/
theorem bit_rd [XHost] {B r : BitVec 64} {h : Nat} (hr : r.toNat = h) (hh : h < 2 ^ 32) (hw : RdOK (B - 268435456#64) (4 * bitWords)) :
    RdOK (bitEa B r) 4 := by
  rw [bitEa_eq hr hh]
  exact hw.sub _ 4 (by unfold bitWords; lia)

/-- The bit's number in its dword as the text computes it: `movl %edi, %ecx; shrl %ecx`, then the low five bits of `cl`. -/
theorem bit_no {r : BitVec 64} {h : Nat} (hr : r.toNat = h) (hh : h < 2 ^ 32) :
    (BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 r >>> 1))).toNat &&& 31 = h / 2 % 32 := by
  rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hr]
  lia

/-- **The text's test found the bit clear** (`shrl %cl, %eax; testb $1, %al`). -/
theorem bit_clear {r : BitVec 64} {h : Nat} {bs : List (BitVec 32)} (hr : r.toNat = h) (hh : h < 2 ^ 32)
    (hc : BitVec.setWidth 8 (bs.getD (h / 64) 0#32 >>>
      ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 r >>> 1))).toNat &&& 31)) &&& 1#8 = 0#8) : bitAt bs h = false := by
  rw [bit_no hr hh] at hc
  have h0 := congrArg (fun b : BitVec 8 => b.getLsbD 0) hc
  rw [← bitAt_test]
  simpa using h0

end ConLecheX86.F2.Prove.Kept.TypeBit
