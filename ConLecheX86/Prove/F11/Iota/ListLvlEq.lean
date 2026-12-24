import ConLecheX86.Prove.F11.Iota.ListLvlEqCuts
import ConLecheX86.Prove.F11.Iota.ListEqModel

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Iota.ListLvlEq

/-! ## The entry's register facts (each its own lemma) -/

theorem flag_of_eq {x : LL} {r1 r2 : BitVec 64} (h1 : r1.toNat = x.as.length) (h2 : r2.toNat = x.bs.length)
    (h : (r1 == r2) = true) : flag x = 1#64 := by
  have e := beq_iff_eq.mp h
  have hl : x.as.length = x.bs.length := by rw [← h1, ← h2, e]
  simp only [flag, if_pos hl]

theorem flag_of_eq' {x : LL} {r1 r2 : BitVec 64} (h1 : r1.toNat = x.as.length) (h2 : r2.toNat = x.bs.length)
    (h : r1 = r2) : flag x = 1#64 := by
  have hl : x.as.length = x.bs.length := by rw [← h1, ← h2, h]
  simp only [flag, if_pos hl]

theorem flag_toNat (x : LL) : (flag x).toNat = (decide (x.as.length = x.bs.length)).toNat := by
  by_cases hl : x.as.length = x.bs.length
  · simp only [flag, if_pos hl, decide_eq_true hl]; rfl
  · simp only [flag, if_neg hl, decide_eq_false hl]; rfl

theorem flag_of_ne {x : LL} {r1 r2 : BitVec 64} (h1 : r1.toNat = x.as.length) (h2 : r2.toNat = x.bs.length)
    (h : (r1 == r2) = false) : flag x = 0#64 := by
  have e : r1 ≠ r2 := by simpa using h
  have hl : x.as.length ≠ x.bs.length := by
    intro hl; apply e; apply BitVec.eq_of_toNat_eq; lia
  simp only [flag, if_neg hl]

theorem min_of_ule {r1 r2 : BitVec 64} {a b : Nat} (h1 : r1.toNat = a) (h2 : r2.toNat = b)
    (h : r2.ult r1 = false) : r1.toNat = min a b := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h; lia

theorem min_of_ult {r1 r2 : BitVec 64} {a b : Nat} (h1 : r1.toNat = a) (h2 : r2.toNat = b)
    (h : r2.ult r1 = true) : r2.toNat = min a b := by
  simp only [BitVec.ult, decide_eq_true_eq] at h; lia

theorem rsp40_al {r : BitVec 64} (h : r.toNat % 16 = 8) (h48 : 48 ≤ r.toNat) : (r - 40#64).toNat % 16 = 0 := by
  rw [toNat_sub_k (by decide) (by lia)]; lia

theorem sub40_add32 (r : BitVec 64) : r - 40#64 + 32#64 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem sub40_add24 (r : BitVec 64) : r - 40#64 + 24#64 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem sub40_add16 (r : BitVec 64) : r - 40#64 + 16#64 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem sub40_add8 (r : BitVec 64) : r - 40#64 + 8#64 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem meas_lt (a : BitVec 64) : a.toNat - 0 < 73786976294838206464 :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_trans a.isLt (by decide))

theorem rsp_sub40 {s t : BitVec 64} (h : t = s + 40#64) (h40 : 40 ≤ t.toNat) : s.toNat = t.toNat - 40 := by
  have e : s = t - 40#64 := by rw [h]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, toNat_sub_k (by decide) h40]

theorem rsp_48 {s t : BitVec 64} (h : t = s + 40#64) : t - BitVec.ofNat 64 48 = s - 8#64 := by
  rw [h]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem succ_toNat {r q : BitVec 64} {i : Nat} (hr : r.toNat = i) (hq : i < q.toNat) : (r + 1#64).toNat = i + 1 := by
  have := q.isLt
  rw [BitVec.toNat_add, hr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 1 < 2 ^ 64 by decide),
    Nat.mod_eq_of_lt (by lia)]

theorem ult_true {r q : BitVec 64} {i : Nat} (hr : r.toNat = i) (h : r.ult q = true) : i < q.toNat := by
  simp only [BitVec.ult, decide_eq_true_eq] at h; lia

theorem ult_false {r q : BitVec 64} {i : Nat} (hr : r.toNat = i) (h : r.ult q = false) : q.toNat ≤ i := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h; lia

variable [XHost] (T : TierI)

end ConLecheX86.Prove.F11.Iota.ListLvlEq
