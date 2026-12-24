import ConLecheX86.Prove.F11.CcvBridge
import ConLecheX86.Prove.F5.ReadC
import ConLecheX86.Prove.F5.HasLooseBVarModel
import ConLecheX86.Prove.F7.Knot
import ConLecheX86.Prove.F11.KCallees
import ConLecheX86.M3a.LiftLink
import ConLecheX86.Compose.Bridge.RefineRes

open Kraken.X64

set_option autoImplicit false

namespace ConLecheX86.Compose.Bridge.CcvHlb278

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F9.Arms (CcvI)
open ConLecheX86.Prove.F5

variable [XHost] (T : TierI) (K : ColdI T.core)
  (hlb : Store → Handle → Bool) (hf : CcvFacts T K hlb) (cap : Nat)

/-! ## The contract -/

omit [XHost] in
theorem pure_of_sat {φ : Prop} {P R : SepProp} {m : Mem 64} (h : m ⊨ (⌜φ⌝ ∗ P) ∗ R) : φ := by
  obtain ⟨hh, hp, -⟩ := h
  rw [sepConj_assoc, pure_sepConj] at hp
  exact (show φ ∧ _ from hp).1

omit [XHost] in
/-- `rax` holds a `Bool` as a number, so `eax` is nonzero exactly when the answer is `true`. -/
theorem resZ_of_toNat {s : MachineData} {b : Bool} (h : s.regs.rax.toBitVec.toNat = b.toNat) :
    (s.regs.rax.toBitVec.setWidth 32 ≠ 0#32) ↔ b = true := by
  have e : s.regs.rax.toBitVec = (if b then 1#64 else 0#64) := by
    apply BitVec.eq_of_toNat_eq
    cases b <;> simp_all
  rw [e]; cases b <;> decide

end ConLecheX86.Compose.Bridge.CcvHlb278
