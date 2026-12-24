import ConLecheX86.F2.Store.Tables2

open Kraken.X64

namespace ConLecheX86.F2.Prove.Walk.Wn

structure StepOK (D : Nat) : Prop where
  ge : 2 ^ 32 ≤ D
  le : D ≤ 2 ^ 32 + 40503

theorem stepOK_plain : StepOK (2 ^ 32) := ⟨by decide, by decide⟩

theorem stepOK_low : StepOK (2 ^ 32 + 40503) := ⟨by decide, by decide⟩

/-- The key of a visit in the walk `N`. -/
def keyD (D e d N : Nat) : BitVec 64 := BitVec.ofNat 64 (N * 2 ^ 48 - d * D + e)

variable {D : Nat}

theorem room_down (hD : StepOK D) {d N : Nat} (hd : d ≤ 65534) (hN : 1 ≤ N) : (N - 1) * 2 ^ 48 + 5935610990 + d * D ≤ N * 2 ^ 48 := by
  have h : d * D ≤ 65534 * (2 ^ 32 + 40503) := Nat.mul_le_mul hd hD.le
  lia

theorem keyD_toNat (hD : StepOK D) {e d N : Nat} (he : e < 2 ^ 32) (hd : d ≤ 65534) (hN : 1 ≤ N) (hN' : N < 2 ^ 16) :
    (keyD D e d N).toNat = N * 2 ^ 48 - d * D + e := by
  have h := room_down hD hd hN
  unfold keyD
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by lia)

theorem keyD_lt_number (hD : StepOK D) {e d N e' d' N' : Nat} (he : e < 2 ^ 32) (hd : d ≤ 65534) (hN : 1 ≤ N) (he' : e' < 2 ^ 32) (hd' : d' ≤ 65534) (hN' : N' < 2 ^ 16)
    (h : N < N') : (keyD D e d N).toNat < (keyD D e' d' N').toNat := by
  have h1 := room_down hD hd' (Nat.le_trans hN (Nat.le_of_lt h))
  rw [keyD_toNat hD he hd hN (Nat.lt_trans h hN'), keyD_toNat hD he' hd' (Nat.le_trans hN (Nat.le_of_lt h)) hN']
  lia

def KeyLe (N : Nat) (key : BitVec 64) : Prop := key.toNat < N * 2 ^ 48 + 2 ^ 32

theorem keyLe_zero (N : Nat) : KeyLe N 0#64 := Nat.lt_of_lt_of_le (Nat.two_pow_pos 32) (Nat.le_add_left _ _)

theorem KeyLe.mono {N M : Nat} {key : BitVec 64} (h : KeyLe N key) (hNM : N ≤ M) : KeyLe M key :=
  Nat.lt_of_lt_of_le h (Nat.add_le_add_right (Nat.mul_le_mul_right _ hNM) _)

theorem keyLe_key (hD : StepOK D) {e d N M : Nat} (he : e < 2 ^ 32) (hd : d ≤ 65534) (hN : 1 ≤ N) (hNM : N ≤ M) (hM : M < 2 ^ 16) : KeyLe M (keyD D e d N) := by
  unfold KeyLe
  rw [keyD_toNat hD he hd hN (Nat.lt_of_le_of_lt hNM hM)]
  lia

theorem not_keyLe (hD : StepOK D) {e d N M : Nat} (he : e < 2 ^ 32) (hd : d ≤ 65534) (hN : N < 2 ^ 16) (h : M < N) : ¬ KeyLe M (keyD D e d N) := by
  have h1 := room_down hD hd (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le M) h))
  unfold KeyLe
  rw [keyD_toNat hD he hd (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le M) h)) hN]
  lia

theorem depth_eq (hD : StepOK D) {e d e' d' n : Nat} (he : e < 2 ^ 32) (he' : e' < 2 ^ 32) (h1 : d * D ≤ n) (h2 : d' * D ≤ n) (h : n - d * D + e = n - d' * D + e') : d = d' := by
  have hge := hD.ge
  rcases Nat.lt_trichotomy d d' with hl | hl | hl
  · have h3 : (d + 1) * D ≤ d' * D := Nat.mul_le_mul_right D hl
    rw [Nat.succ_mul] at h3
    lia
  · exact hl
  · have h3 : (d' + 1) * D ≤ d * D := Nat.mul_le_mul_right D hl
    rw [Nat.succ_mul] at h3
    lia

theorem keyD_inj (hD : StepOK D) {e d N e' d' N' : Nat} (he : e < 2 ^ 32) (hd : d ≤ 65534) (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) (he' : e' < 2 ^ 32) (hd' : d' ≤ 65534)
    (hN1' : 1 ≤ N') (hN' : N' < 2 ^ 16) (h : keyD D e d N = keyD D e' d' N') : e = e' ∧ d = d' ∧ N = N' := by
  have h0 := congrArg BitVec.toNat h
  have hNN : N = N' := by
    rcases Nat.lt_trichotomy N N' with hl | hl | hl
    · exact absurd h0 (Nat.ne_of_lt (keyD_lt_number hD he hd hN1 he' hd' hN' hl))
    · exact hl
    · exact absurd h0.symm (Nat.ne_of_lt (keyD_lt_number hD he' hd' hN1' he hd hN hl))
  subst hNN
  have h1 := room_down hD hd hN1
  have h2 := room_down hD hd' hN1
  rw [keyD_toNat hD he hd hN1 hN, keyD_toNat hD he' hd' hN1 hN] at h0
  have hdd := depth_eq hD he he' (by lia) (by lia) h0
  subst hdd
  exact ⟨by lia, rfl, rfl⟩

theorem keyD_add (hD : StepOK D) {r rdi : BitVec 64} {e d N : Nat} (he : e < 2 ^ 32) (hd : d ≤ 65534) (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) (hr : r = keyD D 0 d N) (hdi : rdi.toNat = e) :
    r + rdi = keyD D e d N := by
  have h := room_down hD hd hN1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hr, keyD_toNat hD (by decide) hd hN1 hN, keyD_toNat hD he hd hN1 hN, hdi, Nat.add_zero]
  exact Nat.mod_eq_of_lt (by lia)

theorem keyD_deeper (hD : StepOK D) {d N : Nat} (hd : d + 1 ≤ 65534) (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) : keyD D 0 d N - BitVec.ofNat 64 D = keyD D 0 (d + 1) N := by
  have h := room_down hD hd hN1
  have hle := hD.le
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, keyD_toNat hD (by decide) (Nat.le_of_succ_le hd) hN1 hN, keyD_toNat hD (by decide) hd hN1 hN, BitVec.toNat_ofNat]
  rw [Nat.succ_mul] at h ⊢
  lia

end ConLecheX86.F2.Prove.Walk.Wn
