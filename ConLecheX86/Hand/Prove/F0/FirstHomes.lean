import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.TappLimit
import ConLecheX86.Prove.F0.LayoutSpecM
import ConLecheX86.Prove.F0.LayoutVals

open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F0.Layout (xOf nb)
open ConLecheX86.Prove.F0.LayoutM (lgAppM lgLamM lgPiM lgGenM)
open ConLecheX86.F2.Prove.F0.TappLimit (tappLimit)

namespace ConLecheX86.Hand.Prove.F0.FirstHomes

/-- One place for `2^k` of `x`, at least `2^n`, at most `c`. -/
def clampR (x k n c : Nat) : Nat := min (max (x / 2 ^ k) (2 ^ n)) c

theorem clampR_le (x k n c : Nat) : clampR x k n c ≤ c := Nat.min_le_right _ _

/-- One place for `2^k` of `x` and `d` places beside them, at most `c`. (`d` stands in front: a sum with a number behind is one that a check peels one by one.) -/
def nearR (x k d c : Nat) : Nat := min (d + x / 2 ^ k) c

theorem nearR_le (x k d c : Nat) : nearR x k d c ≤ c := Nat.min_le_right _ _

/-- The state word of T_GEN's first shift. -/
def S_TGEN_FSHIFT : Nat := 3704

/-- T_APP's near range: `C_TAPP_NEAR_SHIFT = 5`, `C_TAPP_NEAR_MORE = 4194304`. -/
def nearApp (M : LMap) (inl : Nat) : Nat :=
  if M.quarterMark then nearR (xOf inl) 5 4194304 (tappLimit (lgAppM M.toLMap inl)) else tappLimit (lgAppM M.toLMap inl)

/-- T_LAM's first range: `C_FST_SHIFT_LP = 8`, `C_TLAM_FST_LOG = 22`. -/
def fstLam (M : LMap) (inl : Nat) : Nat := if M.quarterMark then clampR (xOf inl) 8 22 (2 ^ lgLamM M.toLMap inl) else 2 ^ lgLamM M.toLMap inl

/-- T_PI's first range: `C_TPI_FST_LOG = 19`. -/
def fstPi (M : LMap) (inl : Nat) : Nat := if M.quarterMark then clampR (xOf inl) 8 19 (2 ^ lgPiM M.toLMap inl) else 2 ^ lgPiM M.toLMap inl

/-- The log of T_GEN's first range: `C_TGEN_FST_LOG = 21`; the text's word is `61 - flgGen`. -/
def flgGen (M : LMap) (inl : Nat) : Nat :=
  if M.quarterMark then min (Nat.log2 (max (xOf inl / 2 ^ 5) (2 ^ 21))) (lgGenM M.toLMap inl) else lgGenM M.toLMap inl

theorem fstLam_le (M : LMap) (inl : Nat) : fstLam M inl ≤ 2 ^ lgLamM M.toLMap inl := by
  unfold fstLam; split
  · exact clampR_le ..
  · exact Nat.le_refl _

theorem fstPi_le (M : LMap) (inl : Nat) : fstPi M inl ≤ 2 ^ lgPiM M.toLMap inl := by
  unfold fstPi; split
  · exact clampR_le ..
  · exact Nat.le_refl _

theorem nearApp_le (M : LMap) (inl : Nat) : nearApp M inl ≤ tappLimit (lgAppM M.toLMap inl) := by
  unfold nearApp; split
  · exact nearR_le ..
  · exact Nat.le_refl _

theorem flgGen_le (M : LMap) (inl : Nat) : flgGen M inl ≤ lgGenM M.toLMap inl := by
  unfold flgGen; split
  · exact Nat.min_le_right _ _
  · exact Nat.le_refl _

/-- The first range has at least eight places. -/
theorem flgGen_ge {M : LMap} {inl : Nat} (h : 3 ≤ lgGenM M.toLMap inl) : 3 ≤ flgGen M inl := by
  have h21 : 21 ≤ Nat.log2 (max (xOf inl / 2 ^ 5) (2 ^ 21)) := (Nat.le_log2 (by have := Nat.two_pow_pos 21; omega)).mpr (Nat.le_max_right _ _)
  unfold flgGen; split <;> omega

/-- The text's clamp of the range: `cmpq M, Y; cmovbq M; cmpq C; cmovaq C`. -/
theorem clamp_eq {Y M C : BitVec 64} {y n c : Nat} (hY : Y.toNat = y) (hM : M.toNat = 2 ^ n) (hC : C.toNat = c) :
    (if C.ult (if Y.ult M = true then M else Y) = true then C else (if Y.ult M = true then M else Y)) = nb (min (max y (2 ^ n)) c) := by
  have hV : (if Y.ult M = true then M else Y).toNat = max y (2 ^ n) := by
    by_cases h : Y.ult M = true
    · have h' := h
      rw [BitVec.ult_eq_decide, decide_eq_true_eq, hY, hM] at h'
      rw [ite_eq_left h, hM]; omega
    · have h' := h
      rw [BitVec.ult_eq_decide, decide_eq_true_eq, hY, hM] at h'
      rw [ite_eq_right h, hY]; omega
  apply BitVec.eq_of_toNat_eq
  have hlt := (if Y.ult M = true then M else Y).isLt
  rw [show (nb (min (max y (2 ^ n)) c)).toNat = min (max y (2 ^ n)) c from by
    show (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)]
  by_cases h : C.ult (if Y.ult M = true then M else Y) = true
  · have h' := h
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, hC, hV] at h'
    rw [ite_eq_left h, hC]; omega
  · have h' := h
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, hC, hV] at h'
    rw [ite_eq_right h, hV]; omega

theorem nb_toNat {n : Nat} (h : n < 2 ^ 64) : (nb n).toNat = n := by
  show (BitVec.ofNat 64 n).toNat = n
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

/-- The same with the number's name. -/
theorem clampR_eq {Y M : BitVec 64} {x k n c : Nat} (hY : Y.toNat = x / 2 ^ k) (hM : M.toNat = 2 ^ n) (hc : c < 2 ^ 64) :
    (if (nb c).ult (if Y.ult M = true then M else Y) = true then nb c else (if Y.ult M = true then M else Y)) = nb (clampR x k n c) :=
  clamp_eq hY hM (nb_toNat hc)

/-- The text's near range: `addq $d, Y; cmpq C; cmovaq C`; no carry. -/
theorem nearR_eq {Y D : BitVec 64} {x k d c : Nat} (hY : Y.toNat = x / 2 ^ k) (hD : D.toNat = d) (hs : x / 2 ^ k + d < 2 ^ 64) (hc : c < 2 ^ 64) :
    (if (nb c).ult (Y + D) = true then nb c else Y + D) = nb (nearR x k d c) := by
  have hV : (Y + D).toNat = x / 2 ^ k + d := by rw [BitVec.toNat_add, hY, hD]; exact Nat.mod_eq_of_lt hs
  have hC := nb_toNat hc
  apply BitVec.eq_of_toNat_eq
  rw [nb_toNat (Nat.lt_of_le_of_lt (nearR_le x k d c) hc)]
  unfold nearR
  by_cases h : (nb c).ult (Y + D) = true
  · have h' := h
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, hC, hV] at h'
    rw [ite_eq_left h, hC]; omega
  · have h' := h
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, hC, hV] at h'
    rw [ite_eq_right h, hV]; omega

/-- The clamped length leaves room for the places beside. -/
theorem near_lt (inl : Nat) : xOf inl / 2 ^ 5 + 4194304 < 2 ^ 64 := by
  have h : xOf inl ≤ ConLecheX86.Model.Layout.C_INLEN_CLAMP := Nat.min_le_right _ _
  have h2 : ConLecheX86.Model.Layout.C_INLEN_CLAMP < 2 ^ 63 := by decide
  omega

/-- A power of two below the word's. -/
theorem pow_lt {L : Nat} (h : L < 32) : 2 ^ L < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)

theorem tapp_lt {L : Nat} (h : L < 32) : tappLimit L < 2 ^ 64 := by
  have := pow_lt h
  unfold ConLecheX86.F2.Prove.F0.TappLimit.tappLimit; omega

/-- The source of the second `bsrq` is not zero. -/
theorem max_ne {Y M : BitVec 64} (hM : 1 ≤ M.toNat) : (if Y.ult M = true then M else Y) ≠ 0 := by
  have hv : 1 ≤ (if Y.ult M = true then M else Y).toNat := by
    split
    · exact hM
    · rename_i hc
      simp only [BitVec.ult_eq_decide, decide_eq_true_eq] at hc
      omega
  intro h0
  rw [h0] at hv
  exact absurd hv (by decide)

theorem fsh_eq {Y M : BitVec 64} {y n L : Nat} (hY : Y.toNat = y) (hM : M.toNat = 2 ^ n) (hy : y < 2 ^ 62) (hn : n < 62) (hL : L ≤ 61) :
    (if (BitVec.setWidth 64 (61#32 - BitVec.setWidth 32 (63#64 - BitVec.clz (if Y.ult M = true then M else Y)))).ult (nb (61 - L)) = true then nb (61 - L)
      else BitVec.setWidth 64 (61#32 - BitVec.setWidth 32 (63#64 - BitVec.clz (if Y.ult M = true then M else Y)))) = nb (61 - min (Nat.log2 (max y (2 ^ n))) L) := by
  have hP : 2 ^ n < 2 ^ 62 := Nat.pow_lt_pow_right (by decide) hn
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hV : (if Y.ult M = true then M else Y).toNat = max y (2 ^ n) := by
    split <;> rename_i hc <;> simp only [BitVec.ult_eq_decide, decide_eq_true_eq] at hc <;> omega
  have hne := max_ne (Y := Y) (M := M) (by omega)
  generalize (if Y.ult M = true then M else Y) = V at hV hne ⊢
  have hb := ConLecheX86.Prove.F0.Layout.bsr_toNat hne
  rw [hV] at hb
  have hlt : Nat.log2 (max y (2 ^ n)) < 62 := (Nat.log2_lt (by omega)).2 (by omega)
  generalize Nat.log2 (max y (2 ^ n)) = k at hb hlt ⊢
  generalize 63#64 - BitVec.clz V = B at hb ⊢
  have hA : (BitVec.setWidth 64 (61#32 - BitVec.setWidth 32 B)).toNat = 61 - k := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_setWidth, hb, BitVec.toNat_ofNat]
    omega
  generalize BitVec.setWidth 64 (61#32 - BitVec.setWidth 32 B) = A at hA ⊢
  have hS : (nb (61 - L)).toNat = 61 - L := nb_toNat (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [nb_toNat (by omega)]
  split <;> rename_i hc <;> rw [BitVec.ult_eq_decide, decide_eq_true_eq, hA, hS] at hc <;> omega

theorem div_lt (inl : Nat) : xOf inl / 2 ^ 5 < 2 ^ 62 := by
  have h := ConLecheX86.Prove.F0.Layout.div_toNat inl 5
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h
  have := (nb (xOf inl)).isLt
  omega

end ConLecheX86.Hand.Prove.F0.FirstHomes
