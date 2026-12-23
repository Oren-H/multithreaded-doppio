import ConLecheX86.Prove.Env.View

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Env

variable {st : Store} {V : EnvV} {img : StoreImg} {e : EnvImg}

/-- A table of the prefix constant `k`: its structure name is the constant's name, whose word is the CREC's
offset. -/
theorem tableOfK_some {V : EnvV} {ews : List (BitVec 64)} {off : List Nat} {k : Nat} {t : ProjTableH}
    (h : tableOfK V ews off k = some t) :
    ∃ c o, V.base.consts[k]? = some c ∧ off[k]? = some o ∧ kindOf ews o = 4 ∧ c5Of ews o ≠ 0 ∧
      t = tableAt ews (c5Of ews o) c := by
  unfold tableOfK at h
  split at h
  · rename_i c o hc ho
    split at h
    · rename_i hif
      exact ⟨c, o, hc, ho, hif.1, hif.2, (Option.some.inj h).symm⟩
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- **`findProjV` from `findTableV`.** -/
theorem findProjV_eq (T : Handle) (i : Nat) :
    V.findProjV st T i = match V.findTableV st T with
      | some t => if i < t.numFields then some (t.entryH i) else none
      | none => none := rfl

namespace TblWord

/-- The CREC's word `o` (`cmpb $4, (%rdx)`, `rdx = EB + 8o`). -/
theorem idx_o {o : Nat} (h : o < 2 ^ 32) : (BitVec.ofNat 64 o * 8#64).toNat / 8 = o := by
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- The CREC's word `o + 5` (`movl 40(%rdx)`). -/
theorem idx_o5 {o : Nat} (h : o < 2 ^ 32) : (BitVec.ofNat 64 o * 8#64 + 40#64).toNat / 8 = o + 5 := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem mul8 (i : Nat) : BitVec.ofNat 64 i * 8#64 = BitVec.ofNat 64 (8 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm]

/-- A u32 load zero-extended: the low half of the word. -/
theorem sw_low (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = fld w 0 32 := by
  simp only [BitVec.toNat_setWidth, fld, Nat.pow_zero, Nat.div_one]
  omega

theorem lo32_lt (w : BitVec 64) : fld w 0 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)

/-- The zero-extended u32 as a number below `2^32`. -/
theorem sw_ofNat (w : BitVec 64) : BitVec.setWidth 64 (BitVec.setWidth 32 w) = BitVec.ofNat 64 (fld w 0 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [sw_low, BitVec.toNat_ofNat]
  have := lo32_lt w
  omega

/-- c5's load (`movl 40(%rdx)`) zero-extended, as c5. -/
theorem sw_c5 (ws : List (BitVec 64)) (o : Nat) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 5) 0#64)) = BitVec.ofNat 64 (c5Of ws o) := sw_ofNat _

theorem ofNat_toNat32 {o : Nat} (h : o < 2 ^ 32) : (BitVec.ofNat 64 o).toNat = o := by
  rw [BitVec.toNat_ofNat]; omega

theorem sw32_ne {w : BitVec 64} (h : (BitVec.setWidth 32 w == 0#32) = false) : fld w 0 32 ≠ 0 := by
  intro h0
  have h1 : BitVec.setWidth 32 w = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [fld, Nat.pow_zero, Nat.div_one] at h0
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [h1] at h
  exact absurd h (by decide)

theorem sw32_eq {w : BitVec 64} (h : BitVec.setWidth 32 w = 0#32) : fld w 0 32 = 0 := by
  have h2 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h2
  simp only [fld, Nat.pow_zero, Nat.div_one]
  omega

/-- The kind byte compare (`cmpb $4`): equal. -/
theorem sw8_eq {w : BitVec 64} (h : BitVec.setWidth 8 w = 4#8) : fld w 0 8 = 4 := by
  have h2 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h2
  simp only [fld, Nat.pow_zero, Nat.div_one]
  omega

/-- The kind byte compare (`cmpb $4`): not equal. -/
theorem sw8_ne {w : BitVec 64} (h : (BitVec.setWidth 8 w == 4#8) = false) : fld w 0 8 ≠ 4 := by
  intro h0
  have h1 : BitVec.setWidth 8 w = 4#8 := by
    apply BitVec.eq_of_toNat_eq
    simp only [fld, Nat.pow_zero, Nat.div_one] at h0
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [h1] at h
  exact absurd h (by decide)

/-- The table's numFields load (`movl 4(%rax), %r8d`) zero-extended: the high half of the word. -/
theorem sw_hi (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32))).toNat = fld w 32 32 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, fld]
  omega

/-- `cmpq %r8, %rsi; jae` not taken: `rsi < numFields` (unsigned 64-bit, exact for every `rsi`). -/
theorem ult_hi {a w : BitVec 64} (h : a.ult (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32))) = true) :
    a.toNat < fld w 32 32 := by
  rw [← sw_hi]
  simpa [BitVec.ult] using h

/-- `cmpq %r8, %rsi; jae` taken: `rsi ≥ numFields`. -/
theorem ult_hi_false {a w : BitVec 64} (h : a.ult (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32))) = false) :
    ¬a.toNat < fld w 32 32 := by
  rw [← sw_hi]
  simpa [BitVec.ult] using h

end TblWord

end ConLecheX86.Prove.Env
