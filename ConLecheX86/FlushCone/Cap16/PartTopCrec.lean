import ConLecheX86.FlushCone.Cap16.TopCrecList
import ConLecheX86.FlushCone.Cap16.TopCrecCells
import ConLecheX86.FlushCone.Cap16.TopCrecCallL
import ConLecheX86.FlushCone.Cap16.PromoteTopInv
import ConLecheX86.FlushCone.Cap16.PromoteArea
import ConLecheX86Text.Checker3C16
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.FlushCone.Cap16.TopIndStep

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom EnvRep EnvAcc CRecOK crecSize kindOf KindAt u32At ListAt
  listWords)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.Prove.Cap16.TopCrec

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top ConLecheX86.Prove.Cap16.EnvFrame
open ConLecheX86.Prove.Cap16.TopValue

variable [XHost]

omit [XHost] in
/-- The kind byte as `cmpl $n, %r13d` sees it (`movzbl` then the 32-bit compare), when `je` is taken. -/
theorem kind_eq_of {w : BitVec 32} {n : Nat} (hn : n < 256)
    (h : BitVec.setWidth 32 (BitVec.setWidth 8 w) = BitVec.ofNat 32 n) : w.toNat % 2 ^ 8 = n := by
  have e := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at e
  omega

omit [XHost] in
/-- The kind byte when `je` falls through. -/
theorem kind_ne_of {w : BitVec 32} {n : Nat} (hn : n < 256)
    (h : (BitVec.setWidth 32 (BitVec.setWidth 8 w) == BitVec.ofNat 32 n) = false) : w.toNat % 2 ^ 8 ≠ n := by
  intro he
  have h' : BitVec.setWidth 32 (BitVec.setWidth 8 w) ≠ BitVec.ofNat 32 n := by simpa using h
  apply h'
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem toNat_setWidth64 (w : BitVec 32) : (BitVec.setWidth 64 w).toNat = w.toNat := by
  simp only [BitVec.toNat_setWidth]; omega

omit [XHost] in
theorem toNat_kind64 (w : BitVec 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 w))).toNat = w.toNat % 2 ^ 8 := by
  simp only [BitVec.toNat_setWidth]; omega

omit [XHost] in
theorem kind_range {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (h : KindAt ws lim o c) :
    kindOf ws o ∈ [1, 2, 3, 4, 5, 6] := by
  unfold kindOf
  cases c <;> simp only [KindAt] at h <;> first | (rw [h]; simp) | (rw [h.1]; simp)

end ConLecheX86.Prove.Cap16.TopCrec
