import ConLecheX86.Hand.Lx.Contracts

open Kraken.X64

open ConLeche ConLecheX86.Model
open ConLecheX86.Prove.F5c (u32Of)

namespace ConLecheX86.Hand.Lx

/-- The low half of `pb + 4 pa` lies `4 pa` past the low half of `pb`. -/
theorem ks_sub_toNat (pb : BitVec 64) {pa : Nat} (hpa : 4 * pa < 2 ^ 32) :
    ((pb + BitVec.ofNat 64 (4 * pa)).setWidth 32 - pb.setWidth 32).toNat = 4 * pa := by
  have := pb.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow] at *
  omega

/-- A slot whose KS is the low half of `pb + 4 pa` names the pool cell `pa`. -/
theorem slotPa_of_KS {pb : BitVec 64} {tws : List (BitVec 64)} {j pa : Nat}
    (hks : lxKS tws j = (pb + BitVec.ofNat 64 (4 * pa)).setWidth 32) (hpa : 4 * pa < 2 ^ 32) :
    slotPa pb tws j = pa := by
  unfold slotPa
  rw [hks, ks_sub_toNat pb hpa]
  omega

/-- The low half of a walk's key word XOR the handle. -/
theorem tag_lo {us n h : Nat} (hus : us < 2 ^ 32) (hn : n < 2 ^ 32) (hh : h < 2 ^ 32) :
    ((keyW us n ^^^ BitVec.ofNat 64 h).setWidth 32).toNat = n ^^^ h := by
  have hk : 2 ^ 32 * us + n < 2 ^ 64 := by omega
  simp only [keyW, BitVec.toNat_setWidth, BitVec.toNat_xor, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega : h < 2 ^ 64), Nat.xor_mod_two_pow,
    Nat.mod_eq_of_lt hh, show (2 ^ 32 * us + n) % 2 ^ 32 = n by omega]

/-- The high half of a walk's key word XOR the handle. -/
theorem tag_hi {us n h : Nat} (hus : us < 2 ^ 32) (hn : n < 2 ^ 32) (hh : h < 2 ^ 32) :
    ((keyW us n ^^^ BitVec.ofNat 64 h) >>> 32).toNat = us := by
  have hk : 2 ^ 32 * us + n < 2 ^ 64 := by omega
  simp only [keyW, BitVec.toNat_ushiftRight, BitVec.toNat_xor, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega : h < 2 ^ 64), Nat.shiftRight_xor_distrib,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, show (2 ^ 32 * us + n) / 2 ^ 32 = us by omega,
    show h / 2 ^ 32 = 0 by omega, Nat.xor_zero]

/-- Two words with equal halves are equal. -/
theorem bv64_eq_of_halves {x y : BitVec 64} (hlo : (x.setWidth 32).toNat = (y.setWidth 32).toNat)
    (hhi : (x >>> 32).toNat = (y >>> 32).toNat) : x = y := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hlo hhi
  omega

/-- **The probe's hit**: TAG and KS of the handle's slot are the walk's, the pool record at `pa` has the key's
count and names: the model hits with the slot's R. -/
theorem lxHit_of_match {pb : BitVec 64} {tws pws : List (BitVec 64)} {sl : Handle → Nat} {k : LxKey}
    {h j : Nat} (hj : sl h = j) (hh : h < 2 ^ 32) (hus : k.us < 2 ^ 32) (hn : k.n < 2 ^ 32)
    (hpa : 4 * k.pa < 2 ^ 32) (hks : k.ks = namesAt pws k.pa k.n) (hrec : u32Of pws (k.pa - 1) = k.n)
    (htag : lxTag tws j = keyW k.us k.n ^^^ BitVec.ofNat 64 h)
    (hKS : lxKS tws j = (pb + BitVec.ofNat 64 (4 * k.pa)).setWidth 32) (hne : lxKS tws j ≠ 0#32) :
    lxHit sl k (lxImg pb tws pws) h = some (lxR tws j).toNat := by
  have hp : slotPa pb tws j = k.pa := slotPa_of_KS hKS hpa
  have hN : slotN pb tws pws j = k.n := by unfold slotN; rw [hp, hrec]
  have hlo : ((lxTag tws j).setWidth 32).toNat ^^^ k.n = h := by
    rw [htag, tag_lo hus hn hh, Nat.xor_comm k.n h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hhi : ((lxTag tws j) >>> 32).toNat = k.us := by rw [htag, tag_hi hus hn hh]
  simp only [BitVec.toNat_setWidth, Nat.reducePow] at hlo
  unfold lxHit lxImg slotImg
  rw [hj]
  simp only [hne, ↓reduceIte]
  simp [hN, hp, hlo, hhi, ← hks]

/-- **The probe's miss**: TAG or KS of the handle's slot differs from the walk's: the model misses. -/
theorem lxHit_none_of_ne {st : Store} {pb : BitVec 64} {tws pws : List (BitVec 64)} {sl : Handle → Nat}
    {k : LxKey} {h j : Nat} (hj : sl h = j) (hh : h < 2 ^ 32) (hus : k.us < 2 ^ 32) (hn : k.n < 2 ^ 32)
    (hsh : LxShape st pb tws pws) (hjl : j < 2 ^ 20)
    (hmiss : lxTag tws j ≠ keyW k.us k.n ^^^ BitVec.ofNat 64 h ∨
      lxKS tws j ≠ (pb + BitVec.ofNat 64 (4 * k.pa)).setWidth 32) :
    lxHit sl k (lxImg pb tws pws) h = none := by
  unfold lxHit lxImg slotImg
  rw [hj]
  by_cases hz : lxKS tws j = 0#32
  · simp [hz]
  simp only [hz, ↓reduceIte]
  split
  · rename_i hc
    exfalso
    obtain ⟨h1, h2, h3, -, h5⟩ := hc
    obtain ⟨hal, -⟩ := hsh.2 j hjl hz
    rcases hmiss with hm | hm
    · apply hm
      apply bv64_eq_of_halves
      · rw [tag_lo hus hn hh]
        rw [← h3, ← h1, Nat.xor_comm, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      · rw [tag_hi hus hn hh]
        exact h2
    · apply hm
      apply BitVec.eq_of_toNat_eq
      unfold slotPa at h5
      have := pb.isLt
      have := (lxKS tws j).isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.reducePow] at hal h5 this ⊢
      omega
  · rfl

end ConLecheX86.Hand.Lx
