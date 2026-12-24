import ConLecheX86.F2.Prove.Walk.KeyDown

namespace ConLecheX86.F2.Prove.Walk.Wn

structure StepTo (D B : Nat) : Prop where
  ge : 2 ^ 32 ≤ D
  room : 2 ^ 32 + B * D ≤ 2 ^ 48

theorem stepTo_plain : StepTo (2 ^ 32) 65535 := ⟨by decide, by decide⟩

variable {D B : Nat}

theorem StepTo.down (hD : StepTo D B) {d N : Nat} (hd : d ≤ B) (hN : 1 ≤ N) : (N - 1) * 2 ^ 48 + 2 ^ 32 + d * D ≤ N * 2 ^ 48 := by
  have h1 : d * D ≤ B * D := Nat.mul_le_mul_right D hd
  have h2 := hD.room
  lia

theorem toNat_to (hD : StepTo D B) {e d N : Nat} (he : e < 2 ^ 32) (hd : d ≤ B) (hN : 1 ≤ N) (hN' : N < 2 ^ 16) : (keyD D e d N).toNat = N * 2 ^ 48 - d * D + e := by
  have h := hD.down hd hN
  unfold keyD
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by lia)

theorem keyLe_to (hD : StepTo D B) {e d N M : Nat} (he : e < 2 ^ 32) (hd : d ≤ B) (hN : 1 ≤ N) (hNM : N ≤ M) (hM : M < 2 ^ 16) : KeyLe M (keyD D e d N) := by
  unfold KeyLe
  rw [toNat_to hD he hd hN (Nat.lt_of_le_of_lt hNM hM)]
  lia

theorem not_keyLe_to (hD : StepTo D B) {e d N M : Nat} (he : e < 2 ^ 32) (hd : d ≤ B) (hN : N < 2 ^ 16) (h : M < N) : ¬ KeyLe M (keyD D e d N) := by
  have h1 : 1 ≤ N := by lia
  have h2 := hD.down hd h1
  unfold KeyLe
  rw [toNat_to hD he hd h1 hN]
  lia

theorem apart_to {D' B' : Nat} (hD : StepTo D B) (hD' : StepTo D' B') {e d N e' d' N' : Nat} (he : e < 2 ^ 32) (hd : d ≤ B) (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) (he' : e' < 2 ^ 32) (hd' : d' ≤ B')
    (hN1' : 1 ≤ N') (hN' : N' < 2 ^ 16) (h : N ≠ N') : keyD D e d N ≠ keyD D' e' d' N' := by
  intro hk
  rcases Nat.lt_or_gt_of_ne h with hl | hl
  · exact not_keyLe_to hD' he' hd' hN' hl (hk ▸ keyLe_to hD he hd hN1 (Nat.le_refl N) hN)
  · exact not_keyLe_to hD he hd hN hl (hk.symm ▸ keyLe_to hD' he' hd' hN1' (Nat.le_refl N') hN')

theorem depth_to (hge : 2 ^ 32 ≤ D) {e d e' d' n : Nat} (he : e < 2 ^ 32) (he' : e' < 2 ^ 32) (h1 : d * D ≤ n) (h2 : d' * D ≤ n) (h : n - d * D + e = n - d' * D + e') : d = d' := by
  rcases Nat.lt_trichotomy d d' with hl | hl | hl
  · have h3 : (d + 1) * D ≤ d' * D := Nat.mul_le_mul_right D hl
    rw [Nat.succ_mul] at h3
    lia
  · exact hl
  · have h3 : (d' + 1) * D ≤ d * D := Nat.mul_le_mul_right D hl
    rw [Nat.succ_mul] at h3
    lia

theorem inj_to (hD : StepTo D B) {e d N e' d' N' : Nat} (he : e < 2 ^ 32) (hd : d ≤ B) (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) (he' : e' < 2 ^ 32) (hd' : d' ≤ B) (hN1' : 1 ≤ N') (hN' : N' < 2 ^ 16)
    (h : keyD D e d N = keyD D e' d' N') : e = e' ∧ d = d' ∧ N = N' := by
  have hNN : N = N' := by
    by_cases hn : N = N'
    · exact hn
    · exact absurd h (apart_to hD hD he hd hN1 hN he' hd' hN1' hN' hn)
  subst hNN
  have h1 := hD.down hd hN1
  have h2 := hD.down hd' hN1
  have h0 := congrArg BitVec.toNat h
  rw [toNat_to hD he hd hN1 hN, toNat_to hD he' hd' hN1 hN] at h0
  have hdd := depth_to hD.ge he he' (by lia) (by lia) h0
  subst hdd
  exact ⟨by lia, rfl, rfl⟩

theorem reg_to {N d e : Nat} {r rdi : BitVec 64} (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) (hd : d ≤ 65535) (he : e < 2 ^ 32) (hr : r.toNat = d) (hdi : rdi.toNat = e) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 (N * 65536)) - r) <<< 32 + rdi = keyD (2 ^ 32) e d N := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_to stepTo_plain he hd hN1 hN, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hr, hdi, Nat.shiftLeft_eq]
  lia

theorem reg_edge {N e : Nat} {rdi : BitVec 64} (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) (he : e < 2 ^ 32) (hdi : rdi.toNat = e) :
    BitVec.setWidth 64 (BitVec.ofNat 32 (N * 65536) - 65535#32) <<< 32 + rdi = keyD (2 ^ 32) e 65535 N := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_to stepTo_plain he (Nat.le_refl _) hN1 hN, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, hdi, Nat.shiftLeft_eq]
  simp only [BitVec.toNat_ofNat]
  lia

def keyP (e d N : Nat) : BitVec 64 := keyD (2 ^ 32) e d N

theorem keyP_toNat {e d N : Nat} (he : e < 2 ^ 32) (hd : d ≤ 65535) (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) : (keyP e d N).toNat = N * 2 ^ 48 - d * 2 ^ 32 + e := toNat_to stepTo_plain he hd hN1 hN

theorem keyP_inj {e d N e' d' N' : Nat} (he : e < 2 ^ 32) (hd : d ≤ 65535) (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) (he' : e' < 2 ^ 32) (hd' : d' ≤ 65535) (hN1' : 1 ≤ N') (hN' : N' < 2 ^ 16)
    (h : keyP e d N = keyP e' d' N') : e = e' ∧ d = d' ∧ N = N' := inj_to stepTo_plain he hd hN1 hN he' hd' hN1' hN' h

theorem keyP_of {e d N : Nat} (he : e < 2 ^ 32) (hd : d ≤ 65535) (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) : KeyLe N (keyP e d N) ∧ ¬ KeyLe (N - 1) (keyP e d N) :=
  ⟨keyLe_to stepTo_plain he hd hN1 (Nat.le_refl N) hN, not_keyLe_to stepTo_plain he hd hN (Nat.sub_lt hN1 (by decide))⟩

theorem keyP_le {e d N M : Nat} (he : e < 2 ^ 32) (hd : d ≤ 65535) (hN1 : 1 ≤ N) (hNM : N ≤ M) (hM : M < 2 ^ 16) : KeyLe M (keyP e d N) := keyLe_to stepTo_plain he hd hN1 hNM hM

theorem keyP_node {e d N : Nat} (he : e < 2 ^ 32) (hd : d ≤ 65535) (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) : (keyP e d N).setWidth 32 = BitVec.ofNat 32 e := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, keyP_toNat he hd hN1 hN, BitVec.toNat_ofNat]
  lia

theorem keyP_reg {N d e : Nat} {r rdi : BitVec 64} (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) (hd : d ≤ 65535) (he : e < 2 ^ 32) (hr : r.toNat = d) (hdi : rdi.toNat = e) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 (N * 65536)) - r) <<< 32 + rdi = keyP e d N := reg_to hN1 hN hd he hr hdi

theorem keyP_reg0 {N e : Nat} {rdi : BitVec 64} (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) (he : e < 2 ^ 32) (hdi : rdi.toNat = e) :
    BitVec.setWidth 64 (BitVec.ofNat 32 (N * 65536)) <<< 32 + rdi = keyP e 0 N := by
  have h := keyP_reg (r := 0#64) hN1 hN (Nat.zero_le _) he rfl hdi
  rwa [BitVec.sub_zero] at h

theorem keyP_reg_edge {N e : Nat} {rdi : BitVec 64} (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) (he : e < 2 ^ 32) (hdi : rdi.toNat = e) :
    BitVec.setWidth 64 (BitVec.ofNat 32 (N * 65536) - 65535#32) <<< 32 + rdi = keyP e 65535 N := reg_edge hN1 hN he hdi

end ConLecheX86.F2.Prove.Walk.Wn
