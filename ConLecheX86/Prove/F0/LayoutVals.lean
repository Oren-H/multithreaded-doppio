import ConLecheX86.Prove.F0.LayoutSpec

open Kraken.X64

open ConLecheX86.Model.Layout

namespace ConLecheX86.Prove.F0.Layout

theorem clamp_eq {inl : Nat} (h : inl < 2 ^ 64) :
    (if (140737488355328#64).ult (BitVec.ofNat 64 inl) = true then 140737488355328#64 else BitVec.ofNat 64 inl) =
      nb (xOf inl) := by
  have hm : inl % 2 ^ 64 = inl := Nat.mod_eq_of_lt h
  apply BitVec.eq_of_toNat_eq
  unfold xOf
  simp only [C_INLEN_CLAMP]
  split <;> rename_i hc <;>
    simp only [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat] at hc <;>
    simp only [BitVec.toNat_ofNat] <;> omega

/-- The source of each `bsrq` is not zero: `max(y, 2^MIN) - 1` with `2^MIN ≥ 2`. -/
theorem dec_ne {Y M : BitVec 64} (hM : 2 ≤ M.toNat) :
    (if Y.ult M = true then M else Y) - 1#64 ≠ 0 := by
  have hv : 2 ≤ (if Y.ult M = true then M else Y).toNat := by
    split
    · exact hM
    · rename_i hc
      simp only [BitVec.ult_eq_decide, decide_eq_true_eq] at hc
      omega
  generalize (if Y.ult M = true then M else Y) = V at hv ⊢
  intro h0
  have h1 : (V - 1#64).toNat = 0 := by rw [h0]; rfl
  rw [BitVec.toNat_sub] at h1
  simp only [BitVec.toNat_ofNat] at h1
  have hlt := V.isLt
  omega

/-- `bsrq`: the index of the highest set bit, `63 - clz a`, is `Nat.log2 a` for `a ≠ 0`. -/
theorem bsr_toNat {a : BitVec 64} (ha : a ≠ 0#64) :
    (63#64 - BitVec.clz a).toNat = Nat.log2 a.toNat := by
  have h1 := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by decide : 0 < 64) ha
  have h2 := BitVec.toNat_lt_two_pow_sub_clz (x := a)
  have hne : a.toNat ≠ 0 := by
    intro h; apply ha; apply BitVec.eq_of_toNat_eq; simp [h]
  have hc : (BitVec.clz a).toNat < 64 := by
    apply Nat.lt_of_not_le
    intro hc
    have h0 : 64 - (BitVec.clz a).toNat = 0 := by omega
    rw [h0] at h2
    omega
  have hlog : Nat.log2 a.toNat = 63 - (BitVec.clz a).toNat := by
    rw [Nat.log2_eq_iff hne]
    refine ⟨?_, ?_⟩
    · exact h1
    · have h3 : 63 - (BitVec.clz a).toNat + 1 = 64 - (BitVec.clz a).toNat := by omega
      rw [h3]; exact h2
  rw [hlog, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

theorem lg_eq {Y M MX : BitVec 64} {y mn mx : Nat} (hY : Y.toNat = y) (hM : M.toNat = 2 ^ mn)
    (hMX : MX.toNat = mx) (h1 : 1 ≤ mn) (h2 : mn < 64) (h3 : mx < 64) :
    (if MX.ult (63#64 - BitVec.clz ((if Y.ult M = true then M else Y) - 1#64) + 1#64) = true then MX
      else 63#64 - BitVec.clz ((if Y.ult M = true then M else Y) - 1#64) + 1#64) = nb (logOf y mn mx) := by
  have _ := h2
  have hp : 2 ≤ 2 ^ mn := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h1
    simpa using this
  have hV : (if Y.ult M = true then M else Y).toNat = max y (2 ^ mn) := by
    split <;> rename_i hc <;> simp only [BitVec.ult_eq_decide, decide_eq_true_eq] at hc <;> omega
  have hne := dec_ne (Y := Y) (M := M) (by omega)
  generalize hD : (if Y.ult M = true then M else Y) - 1#64 = D at hne ⊢
  have hDn : D.toNat = max y (2 ^ mn) - 1 := by
    rw [← hD, BitVec.toNat_sub, hV]
    simp only [BitVec.toNat_ofNat]
    have : max y (2 ^ mn) < 2 ^ 64 := by rw [← hV]; exact BitVec.isLt _
    omega
  have hb := bsr_toNat hne
  have hlt : Nat.log2 D.toNat < 64 := (Nat.log2_lt (by omega)).2 D.isLt
  generalize hB : 63#64 - BitVec.clz D = B at hb ⊢
  have hE : (B + 1#64).toNat = Nat.log2 D.toNat + 1 := by
    rw [BitVec.toNat_add, hb]
    simp only [BitVec.toNat_ofNat]
    omega
  generalize B + 1#64 = E at hE ⊢
  apply BitVec.eq_of_toNat_eq
  unfold logOf
  rw [BitVec.toNat_ofNat, ← hDn]
  split <;> rename_i hc <;> simp only [BitVec.ult_eq_decide, decide_eq_true_eq] at hc <;> omega

/-- The scaled size of the intern tables: `(x * K) >>> 16` with `x = xOf inl ≤ 2^47`, `K < 2^16`. -/
theorem kfp_toNat (inl : Nat) {K : BitVec 64} {kfp : Nat} (hK : K.toNat = kfp) (hk : kfp < 2 ^ 16) :
    ((nb (xOf inl) * K) >>> 16).toNat = kfp * xOf inl / 2 ^ C_KFP_SHIFT := by
  have hx : xOf inl ≤ 140737488355328 := by
    unfold xOf; simp only [C_INLEN_CLAMP]; omega
  have hxm : xOf inl % 2 ^ 64 = xOf inl := Nat.mod_eq_of_lt (by omega)
  have hprod : xOf inl * kfp ≤ 140737488355328 * 65536 :=
    Nat.mul_le_mul hx (by omega)
  have hpm : xOf inl * kfp % 2 ^ 64 = xOf inl * kfp := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat, hK, hxm, hpm,
    Nat.shiftRight_eq_div_pow, Nat.mul_comm]
  rfl

/-- The divided size of the other tables: `x >>> d`. -/
theorem div_toNat (inl d : Nat) : (nb (xOf inl) >>> d).toNat = xOf inl / 2 ^ d := by
  have hx : xOf inl ≤ 140737488355328 := by
    unfold xOf; simp only [C_INLEN_CLAMP]; omega
  have hxm : xOf inl % 2 ^ 64 = xOf inl := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, hxm, Nat.shiftRight_eq_div_pow]

/-- The shift count read from `ecx` (`movl %eax, %ecx; shlq %cl, ...`: the low 8 bits, masked to 6). -/
theorem cnt_eq {L : Nat} (h : L < 64) :
    (BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 L)))).toNat &&& 63 = L := by
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.shiftRight_zero]
  have h63 : (63 : Nat) = 2 ^ 6 - 1 := rfl
  rw [h63, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem shl1_eq {L : Nat} (h : L < 64) : (1#64 <<< L) = nb (2 ^ L) := by
  have _ := h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  simp

/-- A mask: `(2^L - 1) << c`. -/
theorem mask_eq {L c : Nat} (h : L + c ≤ 64) : (nb (2 ^ L) - 1#64) <<< c = nb ((2 ^ L - 1) * 2 ^ c) := by
  have _ := h
  apply BitVec.eq_of_toNat_eq
  have hP : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have h1 : (nb (2 ^ L) - 1#64).toNat = (2 ^ L - 1) % 2 ^ 64 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [BitVec.toNat_shiftLeft, h1, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]

/-- A shift: `k - L` computed in 32 bits (`movl $k, %edi; subl %eax, %edi`), zero-extended. -/
theorem sh_eq {L k : Nat} (h : L ≤ k) (hk : k < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 k - BitVec.setWidth 32 (BitVec.ofNat 64 L)) = nb (k - L) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The load limit: `2^L - 2^L >> 2`. -/
theorem lim_eq {L : Nat} (h : L < 64) : nb (2 ^ L) - nb (2 ^ L) >>> 2 = nb (hotLimit L) := by
  apply BitVec.eq_of_toNat_eq
  have hP : 2 ^ L < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h
  have hm : 2 ^ L % 2 ^ 64 = 2 ^ L := Nat.mod_eq_of_lt hP
  unfold hotLimit
  simp only [EL_LOAD_SHIFT]
  rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hm,
    Nat.shiftRight_eq_div_pow]
  omega

/-- Half the size (`shrq %rdx`). -/
theorem half_eq {L : Nat} (h : L < 64) : nb (2 ^ L) >>> 1 = nb (2 ^ L / 2) := by
  apply BitVec.eq_of_toNat_eq
  have hP : 2 ^ L < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h
  have hm : 2 ^ L % 2 ^ 64 = 2 ^ L := Nat.mod_eq_of_lt hP
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hm, Nat.shiftRight_eq_div_pow]
  omega

end ConLecheX86.Prove.F0.Layout
