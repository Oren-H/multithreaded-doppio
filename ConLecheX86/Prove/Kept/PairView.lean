import ConLecheX86.Prove.Kept.PutView
import X86WP.Heap.Field

open Kraken.X64

open X86WP.Heap
open ConLecheX86.Prove.Store (HC)

namespace ConLecheX86.Prove.Kept

namespace PairImg

theorem set_lt (p : PairImg) (a b : Nat) : p.set a b < p.n := by
  unfold set n
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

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

end PairImg

end ConLecheX86.Prove.Kept
