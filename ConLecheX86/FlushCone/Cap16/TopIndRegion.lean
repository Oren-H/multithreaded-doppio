import ConLecheX86.FlushCone.Cap16.TopIndArgs

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom EnvRep EnvAcc CRecOK crecSize kindOf KindAt u32At c5Of
  listWords tableWords)
open ConLecheX86.Prove.Env.Halves

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ConLecheX86.Prove.Cap16.TopInd

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top ConLecheX86.Prove.Cap16.EnvFrame
open ConLecheX86.Prove.Cap16.TopValue (Spat rsp40 rsp48 sat_close_body wpS_body wpS_open4)

variable [XHost]

/-! ## Moves of the goal -/

/-- `rbx` written with the value it is known to hold. -/
theorem wpS_rbx' {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {v : BitVec 64} (h : s.regs.rbx.toBitVec = v)
    (hw : wpS p Q E { s with regs := { s.regs with rbx := UInt64.ofBitVec v } } M) : wpS p Q E s M := by
  subst h; exact hw

/-- The memory weakened. -/
theorem wpS_conseq {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {A B : SepProp} (h : A ⊢ B) (hw : wpS p Q E s (Satisfies B)) : wpS p Q E s (Satisfies A) :=
  fun m hm => hw m (Satisfies.mono h hm)

/-- A byte range inside ENV is writable. -/
theorem env_within {eb : BitVec 64} {L a n : Nat} (h : WrOK eb L) (hle : a + n ≤ L) :
    WrOK (eb + BitVec.ofNat 64 a) n := by
  refine WrOK.within h ?_
  rw [BitVec.add_comm eb, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  have := Nat.mod_le a (2 ^ 64)
  omega

/-! ## A header half carved out of the cut's memory -/

/-! ## The zero path's frame -/

/-! ## The record is an IND -/

/-! ## The header word through the three writes -/

theorem kind_size_keep {ws ws' : List (BitVec 64)} {o : Nat} (h : ws'.getD o 0 = ws.getD o 0) :
    kindOf ws' o = kindOf ws o ∧ crecSize ws' o = crecSize ws o := by
  unfold kindOf crecSize; rw [h]; exact ⟨rfl, rfl⟩

/-! ## Small facts -/

theorem setw_toNat (v : BitVec 32) : (BitVec.setWidth 64 v).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := v.isLt; omega)

/-- What a callee that gives up leaves: anything, beside the caller's frame. -/
theorem ends_drop {F X R : SepProp} (e : F = (X ∗ R)) {m : DataMem} (hm : m ⊨ anyHeap ∗ F) :
    m ⊨ anyHeap ∗ R := by
  rw [e, ← sepConj_assoc] at hm
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

/-! ## The region -/

end ConLecheX86.Prove.Cap16.TopInd
