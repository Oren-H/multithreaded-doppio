import ConLecheX86.Prove.F11.CrestIpwOwn
import ConLecheX86.Prove.F11.NestC
import ConLecheX86.Prove.F11.ReplaceK
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F11.Tier
import ConLecheX86.M3a.RedBase
import ConLecheX86.Prove.F11.RfvPolicy
import ConLecheX86.Prove.Store.StoreLemmas

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Crest

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest

def resL (v : Handle) (σ' : RState) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = v ∧ (σ'.store.decodeL v).isSome

structure SA where
  u : Handle

def SA.regs (σ : RState) (x : SA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.u ∧ (σ.store.decodeL x.u).isSome

section Forms

variable (V : KView) [XHost]

end Forms

/-! ## The crests' contracts with the names bound -/

section Contracts

variable [XHost] (T : TierI)

end Contracts

/-! ## The model at the tier's context -/

section Model

variable (T : TierI)

end Model

/-! ## Lists and handles -/

theorem take_set_succ {α : Type} {l : List α} {i : Nat} (hi : i < l.length) (v : α) :
    (l.set i v).take (i + 1) = l.take i ++ [v] := by
  rw [List.take_succ, List.take_set_of_le (Nat.le_refl i), List.getElem?_set_self hi]
  rfl

/-- A level handle that decodes lies in `[1, 2^32)` (under `WF`). -/
theorem decodeL_lt32 {st : Store} {h : Handle} (hwf : st.WF) (hd : (st.decodeL h).isSome) : h < 2 ^ 32 := by
  have hv : ∃ v, st.viewL? h = some v := by
    cases hvl : st.viewL? h with
    | none => rw [Store.decodeL, hvl] at hd; simp at hd
    | some v => exact ⟨v, rfl⟩
  obtain ⟨v, hv⟩ := hv
  have hn : st.node? h = some (.l v) := by
    revert hv
    unfold Store.viewL?
    split
    · intro hv; cases hv; assumption
    · intro hv; cases hv
  exact (handle_bounds hwf hn).2

/-! ## The u32 cells of a region -/

theorem pts32_memRegion (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h; exact h

theorem words32_memRegion : ∀ (vs : List (BitVec 32)) (a : BitVec 64), 4 * vs.length ≤ 2 ^ 64 →
    X86WP.Heap.pointsToWords32 a vs ⊢ memRegion a (4 * vs.length)
  | [], a, _ => by
    rw [X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact SepProp.entails_refl _
  | v :: vs, a, h => by
    rw [X86WP.Heap.pointsToWords32_cons, List.length_cons, show 4 * (vs.length + 1) = 4 + 4 * vs.length by omega,
      memRegion_split a 4 (4 * vs.length) (by simp only [List.length_cons] at h; omega)]
    exact SepProp.sepConj_mono (pts32_memRegion a v)
      (words32_memRegion vs (a + 4#64) (by simp only [List.length_cons] at h; omega))

/-- Every 4-byte list is the little-endian bytes of one 32-bit word. -/
theorem bytesW_W32_surj (bs : List (BitVec 8)) (hl : bs.length = 4) :
    ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

/-- A 4-byte region is one u32 cell, contents any. -/
theorem memRegion_four (a : BitVec 64) : memRegion a 4 = (∃∗ v : BitVec 32, a ↦₃₂ v) := by
  rw [memRegion_eq_bytes (by decide)]
  ext h
  constructor
  · rintro ⟨bs, hb⟩
    dsimp only at hb
    rw [pure_sepConj] at hb
    obtain ⟨v, hv⟩ := bytesW_W32_surj bs hb.1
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

/-- A region of `4 n` bytes is `n` u32 cells, contents any. -/
theorem memRegion_words32 : ∀ (n : Nat) (a : BitVec 64), 4 * n ≤ 2 ^ 64 →
    memRegion a (4 * n) ⊢ ∃∗ old : List (BitVec 32), ⌜old.length = n⌝ ∗ X86WP.Heap.pointsToWords32 a old
  | 0, a, _ => by
    rw [Nat.mul_zero, memRegion_zero]
    refine SepProp.entails_trans ?_ (sepExists_intro [])
    rw [X86WP.Heap.pointsToWords32_nil, sepConj_emp]
    exact Entails.pure_right_only rfl (SepProp.entails_refl _)
  | n + 1, a, h => by
    rw [show 4 * (n + 1) = 4 + 4 * n by omega, memRegion_split a 4 (4 * n) (by omega), memRegion_four]
    refine SepProp.entails_trans (sepConj_mono_right (memRegion_words32 n (a + BitVec.ofNat 64 4) (by omega))) ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun v => ?_
    rw [sepConj_sepExists]
    refine sepExists_elim fun old => ?_
    refine SepProp.entails_trans ?_ (sepExists_intro (v :: old))
    rw [X86WP.Heap.pointsToWords32_cons, sepConj_pure_left_comm]
    refine Entails.pure_left fun hl => Entails.pure_right (by simp [hl]) ?_
    exact SepProp.entails_refl _

/-- A region of `4 n` bytes IS `n` u32 cells, contents any (both ways; the list's length in its type). -/
theorem memRegion_words32B (n : Nat) (a : BitVec 64) (h : 4 * n ≤ 2 ^ 64) :
    memRegion a (4 * n) = ∃∗ bw : {l : List (BitVec 32) // l.length = n}, X86WP.Heap.pointsToWords32 a bw.1 := by
  ext hp
  constructor
  · intro hr
    obtain ⟨old, hold⟩ := memRegion_words32 n a h hp hr
    dsimp only at hold
    rw [pure_sepConj] at hold
    exact ⟨⟨old, hold.1⟩, hold.2⟩
  · rintro ⟨⟨bw, hl⟩, hw⟩
    have := words32_memRegion bw a (by rw [hl]; exact h) hp hw
    rwa [hl] at this

theorem sat_ex {α : Sort _} {P : α → SepProp} {m : Mem 64} (h : m ⊨ ∃∗ x, P x) : ∃ x, m ⊨ P x := by
  obtain ⟨hh, ⟨x, hp⟩, hk⟩ := h
  exact ⟨x, hh, hp, hk⟩

/-! ## The buffer's size -/

/-- The buffer of `n` u32 results, rounded up to 16 bytes (the text's `(4 n + 15) & -16`). -/
def bufSz (n : Nat) : Nat := (4 * n + 15) / 16 * 16

/-- The mask `-16` on a 64-bit number rounds it down to a multiple of 16. -/
theorem land_mask16 {n : Nat} (hn : n < 2 ^ 64) : n &&& (2 ^ 64 - 16) = n / 16 * 16 := by
  have hm : (2 ^ 64 - 16 : Nat) = (2 ^ 60 - 1) <<< 4 := by rw [Nat.shiftLeft_eq]
  have hq : n / 16 * 16 = (n >>> 4) <<< 4 := by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [hm, hq]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases h4 : 4 ≤ i
  · by_cases h64 : i < 64
    · have e : 4 + (i - 4) = i := by omega
      simp [h4, show i - 4 < 60 by omega, e]
    · have : n.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [this, h4, show ¬ i - 4 < 60 by omega]
  · simp [h4]

theorem bufSz_ge (k : Nat) : 4 * k ≤ bufSz k := by
  unfold bufSz; omega

theorem bufSz_lt (k : Nat) : bufSz k < 4 * k + 16 := by
  unfold bufSz; omega

theorem bufSz_mod (k : Nat) : bufSz k % 16 = 0 := by
  unfold bufSz; omega

end ConLecheX86.Prove.F11.Crest
