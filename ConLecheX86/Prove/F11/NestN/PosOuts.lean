import ConLecheX86.Prove.F11.NestN.PosFlat
import ConLecheX86.Prove.F11.NestState

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.Nest (OutsCells nkCode)

namespace ConLecheX86.Prove.F11.NestN.Nctx

variable [XHost]

/-- `16 + 16 n` as an address step. -/
theorem ofNat_sixteen_succ (n : Nat) :
    (16#64 : BitVec 64) + BitVec.ofNat 64 (16 * n) = BitVec.ofNat 64 (16 * (n + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A zero address step. -/
theorem add_ofNat_zero (O : BitVec 64) : O + BitVec.ofNat 64 0 = O := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := O.isLt
  omega

/-- **The OUTS array cut in two**: the entries of `L₁` from `O`, the entries of `L₂` from `O + 16 |L₁|`. -/
theorem outsCells_append :
    ∀ (L₁ L₂ : List (List NestFieldKind × Handle)) (O : BitVec 64),
      OutsCells O (L₁ ++ L₂) = OutsCells O L₁ ∗ OutsCells (O + BitVec.ofNat 64 (16 * L₁.length)) L₂
  | [], L₂, O => by
    show OutsCells O L₂ = OutsCells O [] ∗ _
    simp only [List.length_nil, Nat.mul_zero, add_ofNat_zero]
    show _ = SepProp.emp ∗ _
    rw [emp_sepConj]
  | (ks, closed) :: rest, L₂, O => by
    show (∃∗ w0 : BitVec 64, ∃∗ kp : BitVec 64,
        ⌜(lo32 [w0, kp] 0).toNat = closed ∧ (hi32 [w0, kp] 0).toNat = ks.length ∧
          WrOK kp (4 * ks.length)⌝ ∗
          (O ↦₆₄* [w0, kp]) ∗ ConLecheX86.Prove.F9.pointsToWords32RO kp (ks.map fun k => BitVec.ofNat 32 (nkCode k)) ∗
            OutsCells (O + 16#64) (rest ++ L₂)) =
      (∃∗ w0 : BitVec 64, ∃∗ kp : BitVec 64,
        ⌜(lo32 [w0, kp] 0).toNat = closed ∧ (hi32 [w0, kp] 0).toNat = ks.length ∧
          WrOK kp (4 * ks.length)⌝ ∗
          (O ↦₆₄* [w0, kp]) ∗ ConLecheX86.Prove.F9.pointsToWords32RO kp (ks.map fun k => BitVec.ofNat 32 (nkCode k)) ∗
            OutsCells (O + 16#64) rest) ∗ OutsCells (O + BitVec.ofNat 64 (16 * (rest.length + 1))) L₂
    rw [sepExists_sepConj]
    congr 1
    funext w0
    rw [sepExists_sepConj]
    congr 1
    funext kp
    rw [outsCells_append rest L₂ (O + 16#64)]
    have e : O + 16#64 + BitVec.ofNat 64 (16 * rest.length) =
        O + BitVec.ofNat 64 (16 * (rest.length + 1)) := by
      rw [BitVec.add_assoc, ofNat_sixteen_succ]
    rw [e]
    simp only [sepConj_assoc]

/-- One entry peeled off the front of the remaining list. -/
theorem outsCells_cons (O : BitVec 64) (ks : List NestFieldKind) (closed : Handle)
    (rest : List (List NestFieldKind × Handle)) :
    OutsCells O ((ks, closed) :: rest) =
      ∃∗ w0 : BitVec 64, ∃∗ kp : BitVec 64,
        ⌜(lo32 [w0, kp] 0).toNat = closed ∧ (hi32 [w0, kp] 0).toNat = ks.length ∧
          WrOK kp (4 * ks.length)⌝ ∗
          (O ↦₆₄* [w0, kp]) ∗ ConLecheX86.Prove.F9.pointsToWords32RO kp (ks.map fun k => BitVec.ofNat 32 (nkCode k)) ∗
            OutsCells (O + 16#64) rest := rfl

/-- The empty tail. -/
theorem outsCells_nil (O : BitVec 64) : OutsCells O [] = SepProp.emp := rfl

end ConLecheX86.Prove.F11.NestN.Nctx
