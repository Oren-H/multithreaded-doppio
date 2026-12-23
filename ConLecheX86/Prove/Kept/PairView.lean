import ConLecheX86.Prove.Kept.PutView
import X86WP.Heap.Field

open Kraken.X64

open X86WP.Heap
open ConLecheX86.Prove.Store (HC)

namespace ConLecheX86.Prove.Kept

namespace PairImg

theorem set_lt (p : PairImg) (a b : Nat) : p.set a b < p.n := by
  unfold set n
  have h1 := (HC * key a b).isLt
  by_cases hl : p.lg ≤ 64
  · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.add_sub_cancel' hl]; exact h1
  · have : 64 - p.lg = 0 := by omega
    rw [this, Nat.pow_zero, Nat.div_one]
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))

theorem word_put (p : PairImg) (e : Bool) (a b : Nat) (r : Bool) (i : Nat) (hl : 4 * p.set a b + 3 < p.ws.length) :
    (p.put e a b r).word i =
      if i = 4 * p.set a b then key a b
      else if i = 4 * p.set a b + 1 then val e r
      else if i = 4 * p.set a b + 2 then p.word (4 * p.set a b)
      else if i = 4 * p.set a b + 3 then p.word (4 * p.set a b + 1)
      else p.word i := by
  simp only [put, word]
  generalize 4 * p.set a b = j at hl ⊢
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set]
  by_cases h0 : i = j
  · subst h0; simp [show i < p.ws.length by omega]
  by_cases h1 : i = j + 1
  · subst h1; simp [show j + 1 < p.ws.length by omega]
  by_cases h2 : i = j + 2
  · subst h2; simp [show j + 2 < p.ws.length by omega]
  by_cases h3 : i = j + 3
  · subst h3; simp [show j + 3 < p.ws.length by omega]
  simp [h0, h1, h2, h3, Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3]

theorem val_tower (e r : Bool) : fld (val e r).toNat 8 8 = e.toNat := by
  cases e <;> cases r <;> decide

theorem val_byte (e r : Bool) : fld (val e r).toNat 0 8 = r.toNat := by
  cases e <;> cases r <;> decide

theorem word_putP (p : PairImg) (e : Bool) (a b : Nat) (r : Bool) (g i : Nat)
    (hl : 4 * p.set a b + 3 < p.ws.length) :
    (p.putP e a b r g).word i =
      if i = 4 * p.set a b then key a b
      else if i = 4 * p.set a b + 1 then valP e r g
      else if i = 4 * p.set a b + 2 then p.word (4 * p.set a b)
      else if i = 4 * p.set a b + 3 then p.word (4 * p.set a b + 1)
      else p.word i := by
  simp only [putP, word]
  generalize 4 * p.set a b = j at hl ⊢
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set]
  by_cases h0 : i = j
  · subst h0; simp [show i < p.ws.length by omega]
  by_cases h1 : i = j + 1
  · subst h1; simp [show j + 1 < p.ws.length by omega]
  by_cases h2 : i = j + 2
  · subst h2; simp [show j + 2 < p.ws.length by omega]
  by_cases h3 : i = j + 3
  · subst h3; simp [show j + 3 < p.ws.length by omega]
  simp [h0, h1, h2, h3, Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3]

theorem valP_toNat (e r : Bool) {g : Nat} (hg : g < 2 ^ 32) :
    (valP e r g).toNat = r.toNat + 256 * (2 + e.toNat) + 2 ^ 32 * g := by
  have h1 := Bool.toNat_le e
  have h2 := Bool.toNat_le r
  rw [valP, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

theorem valP_tower (e r : Bool) {g : Nat} (hg : g < 2 ^ 32) : fld (valP e r g).toNat 8 8 = 2 + e.toNat := by
  have h1 := Bool.toNat_le e
  have h2 := Bool.toNat_le r
  rw [valP_toNat e r hg, fld_def]; omega

theorem valP_byte (e r : Bool) {g : Nat} (hg : g < 2 ^ 32) : fld (valP e r g).toNat 0 8 = r.toNat := by
  have h1 := Bool.toNat_le e
  have h2 := Bool.toNat_le r
  rw [valP_toNat e r hg, fld_def]; omega

theorem wayRead_put_other {p : PairImg} {e : Bool} {a b : Nat} {r : Bool} (hl : 4 * p.set a b + 3 < p.ws.length)
    {o : Nat} (e' : Bool) (a' b' : Nat) (h1 : o + 1 < 4 * p.set a b ∨ 4 * p.set a b + 3 < o) :
    (p.put e a b r).wayRead o e' a' b' = p.wayRead o e' a' b' := by
  simp only [wayRead]
  rw [word_put p e a b r _ hl, word_put p e a b r _ hl]
  have n0 : o ≠ 4 * p.set a b := by omega
  have n1 : o ≠ 4 * p.set a b + 1 := by omega
  have n2 : o ≠ 4 * p.set a b + 2 := by omega
  have n3 : o ≠ 4 * p.set a b + 3 := by omega
  have m0 : o + 1 ≠ 4 * p.set a b := by omega
  have m1 : o + 1 ≠ 4 * p.set a b + 1 := by omega
  have m2 : o + 1 ≠ 4 * p.set a b + 2 := by omega
  have m3 : o + 1 ≠ 4 * p.set a b + 3 := by omega
  simp only [n0, n1, n2, n3, m0, m1, m2, m3, ↓reduceIte]

theorem wayRead_put_w0 {p : PairImg} {e : Bool} {a b : Nat} {r : Bool} (hl : 4 * p.set a b + 3 < p.ws.length)
    (e' : Bool) (a' b' : Nat) :
    (p.put e a b r).wayRead (4 * p.set a b) e' a' b' =
      if key a b = key a' b' ∧ e.toNat = e'.toNat then some (r.toNat + 1) else none := by
  simp only [wayRead]
  rw [word_put p e a b r _ hl, word_put p e a b r _ hl]
  simp only [↓reduceIte, show 4 * p.set a b + 1 ≠ 4 * p.set a b by omega, val_tower, val_byte]

theorem wayRead_put_w1 {p : PairImg} {e : Bool} {a b : Nat} {r : Bool} (hl : 4 * p.set a b + 3 < p.ws.length)
    (e' : Bool) (a' b' : Nat) :
    (p.put e a b r).wayRead (4 * p.set a b + 2) e' a' b' = p.wayRead (4 * p.set a b) e' a' b' := by
  simp only [wayRead]
  rw [word_put p e a b r _ hl, word_put p e a b r _ hl]
  simp only [↓reduceIte, show 4 * p.set a b + 2 ≠ 4 * p.set a b by omega,
    show 4 * p.set a b + 2 ≠ 4 * p.set a b + 1 by omega, show 4 * p.set a b + 2 + 1 = 4 * p.set a b + 3 from rfl,
    show 4 * p.set a b + 3 ≠ 4 * p.set a b by omega, show 4 * p.set a b + 3 ≠ 4 * p.set a b + 1 by omega,
    show 4 * p.set a b + 3 ≠ 4 * p.set a b + 2 by omega]

/-- **The PAIR after `pm_put`'s write.** -/
theorem get_put {p : PairImg} (hok : PairOK p) (e : Bool) (a b : Nat) (r : Bool) (e' : Bool) (a' b' : Nat) :
    (p.put e a b r).get e' a' b' =
      if p.set a' b' = p.set a b then
        (if key a b = key a' b' ∧ e.toNat = e'.toNat then r.toNat + 1
         else (p.wayRead (4 * p.set a b) e' a' b').getD 0)
      else p.get e' a' b' := by
  have hs := set_lt p a b
  have hs' := set_lt p a' b'
  have hlen := hok.len
  have hl : 4 * p.set a b + 3 < p.ws.length := by rw [hlen]; omega
  have hset : (p.put e a b r).set a' b' = p.set a' b' := rfl
  unfold get
  rw [hset]
  by_cases hsame : p.set a' b' = p.set a b
  · rw [if_pos hsame, hsame, wayRead_put_w0 hl, wayRead_put_w1 hl]
    by_cases hk : key a b = key a' b' ∧ e.toNat = e'.toNat
    · simp only [hk, and_self, ↓reduceIte]
    · simp only [hk, ↓reduceIte]
      cases p.wayRead (4 * p.set a b) e' a' b' <;> rfl
  · rw [if_neg hsame]
    have hlt : 4 * p.set a' b' + 3 < 4 * p.set a b ∨ 4 * p.set a b + 3 < 4 * p.set a' b' := by omega
    rw [wayRead_put_other hl e' a' b' (by omega), wayRead_put_other hl e' a' b' (by omega)]

end PairImg

end ConLecheX86.Prove.Kept
