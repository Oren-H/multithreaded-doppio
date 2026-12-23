import ConLecheX86.F2.Prove.F9.PinsC.ByteOpCuts
import ConLecheX86.M6.BiSlots
import ConLecheX86.Prove.F9.PinView
import ConLecheX86.M4a.NamesLink

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Link ConLecheX86.Prove.F9.Pin

namespace ConLecheX86.F2.Prove.F9.PinsC.ByteOpCertify
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC

/-- The run of the pinned table on values, with its slots `gH`. -/
theorem gH_run : ∃ g, runG biStrs biSteps ⟨emptyG, []⟩ = some g ∧ gH = g.H := by
  obtain ⟨g, hg, -, -⟩ := gRun_some
  exact ⟨g, hg, by unfold gH; rw [hg]⟩

theorem byteOp_mem {o : Nat} (ho : o < 3) : byteOpNames.getD o .anonymous ∈ byteOpNames := by
  revert o; decide

/-- The slots of the three operations, by their number. -/
theorem byteOp_slots : ∀ o, o < 3 → byteTySlot (byteOpNames.getD o .anonymous) = tySlot o ∧
    byteEqnBase (byteOpNames.getD o .anonymous) = eqnBase (7 + o) ∧
    (byteOpEquations 0 (byteOpNames.getD o .anonymous)).length ≤ 7 := by
  decide

/-- **The slots' facts of `byte_op_certify`.** -/
theorem byteFacts : ByteFacts := by
  obtain ⟨g, hg, hgH⟩ := gH_run
  refine ⟨gN_wk .uint8Name, gN_wk .natModName, gN_wk .bitVecName, gN_wk .finName, fun o ho => ?_, fun o ho => ?_,
    fun o ho => ?_⟩
  · rw [hgH, ← (byteOp_slots o ho).1]; exact byteTy_at hg (byteOp_mem ho)
  · obtain ⟨h1, h2⟩ := byteEqn_at hg (byteOp_mem ho)
    rw [(byteOp_slots o ho).2.1] at h1 h2
    rw [hgH]
    exact ⟨(byteOp_slots o ho).2.2, h1, h2⟩
  · revert o; decide

/-- The shape test of a literal's constant at `UInt8` is the test of its type. -/
theorem litNameOk_uint8 (env : Env) : litNameOk env uint8Name = uint8TyOk (env.find? uint8Name) := by
  unfold litNameOk
  cases h : env.find? uint8Name with
  | none => rfl
  | some c => simp (decide := true) only [litShapeOk, Env.find?_name h, ↓reduceIte]

end ConLecheX86.F2.Prove.F9.PinsC.ByteOpCertify
