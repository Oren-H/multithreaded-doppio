import ConLecheX86.FlushCone.Cap16.TopEnvFrame

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Env
open ConLecheX86.Prove.Store (fld)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.Prove.Cap16.EnvFrame

/-- **`u32At ws p m` is half `2 p + m`, as a number** (`m < 2`: `m = 0` is the low half of word `p`, `m = 1`
the high half). -/
theorem u32At_eq_half (ws : List (BitVec 64)) (p m : Nat) (hm : m < 2) :
    u32At ws p m = ((halves ws).getD (2 * p + m) 0).toNat := by
  have hw : (ws.getD p 0).toNat
      = ((halves ws).getD (2 * p) 0).toNat + ((halves ws).getD (2 * p + 1) 0).toNat * 2 ^ 32 := by
    rw [getD_halves ws p, append_toNat]
  have hlo := ((halves ws).getD (2 * p) 0).isLt
  have hhi := ((halves ws).getD (2 * p + 1) 0).isLt
  have h32 : 0 < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.zero_le _) hlo
  match m, hm with
  | 0, _ =>
    show (ws.getD p 0).toNat / 1 % 2 ^ 32 = ((halves ws).getD (2 * p) 0).toNat
    rw [Nat.div_one, hw, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo]
  | 1, _ =>
    show (ws.getD p 0).toNat / 2 ^ 32 % 2 ^ 32 = ((halves ws).getD (2 * p + 1) 0).toNat
    rw [hw, Nat.add_mul_div_right _ _ h32, Nat.div_eq_of_lt hlo, Nat.zero_add,
      Nat.mod_eq_of_lt hhi]

theorem u32At_setHalves_out (ws : List (BitVec 64)) (j : Nat) (vs : List (BitVec 32))
    (hj : j + vs.length ≤ 2 * ws.length) (p m : Nat) (hm : m < 2)
    (hout : 2 * p + m < j ∨ j + vs.length ≤ 2 * p + m) :
    u32At (setHalves ws j vs) p m = u32At ws p m := by
  rw [u32At_eq_half _ _ _ hm, u32At_eq_half _ _ _ hm, halves_getD_out ws j vs hj (2 * p + m) hout]

theorem u32At_zero_setHalves (ws : List (BitVec 64)) (j : Nat) (vs : List (BitVec 32))
    (hj : j + vs.length ≤ 2 * ws.length) (hpos : 1 ≤ j) :
    u32At (setHalves ws j vs) 0 0 = u32At ws 0 0 :=
  u32At_setHalves_out ws j vs hj 0 0 (by omega) (by omega)

/-- **The geometry carries across a list write**: what held of the entry's image against the ghost's holds
against the ghost after the call. -/
theorem envGeom_trans_setHalves {e0 e : ConLecheX86.Prove.Env.EnvImg} (j : Nat) (vs : List (BitVec 32))
    (hg : ConLecheX86.Prove.Env.EnvGeom e0 e) (hj : j + vs.length ≤ 2 * e.ews.length) :
    ConLecheX86.Prove.Env.EnvGeom e0 (e.setHalves j vs) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hg
  exact ⟨g1, (length_setHalves e.ews j vs hj).trans g2, g3, g4, g5, g6, g7, g8⟩

end ConLecheX86.Prove.Cap16.EnvFrame
