import ConLecheX86.Prove.F11.Drv.ReduceMembersSpec
import ConLecheX86.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.Prove.F11.DpinsLemmas
import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.F11.G4.LitShapeHitList

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.View
open X86WP X86WP.Heap

namespace ConLecheX86.Prove.F11.G4.LitShapeHit

variable (T : TierI)

/-! ## The fourteen names of `litShapeOk`, in the order the chain reaches them -/

section Names
variable {fe : EnvV} {st : Store} {hs : List (BitVec 32)} {s : RState}

end Names

section Shapes
variable {v : ConLeche.ConstantVal}

theorem natIndOk_shape (h : ConLeche.natIndOk (some (.indInfo v {})) = true) :
    v.levelParams = [] ∧ v.type = .sort (.succ .zero) := by
  obtain ⟨n, lps, ty⟩ := v
  rcases lps with _ | ⟨P, rest⟩
  · simp only [ConLeche.natIndOk, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨rfl, h.2⟩
  · simp [ConLeche.natIndOk] at h

theorem natZeroOk_shape (h : ConLeche.natZeroOk (some (.ctorInfo v 0 0 ConLeche.natName)) = true) :
    v.levelParams = [] ∧ v.type = .const ConLeche.natName [] := by
  obtain ⟨n, lps, ty⟩ := v
  rcases lps with _ | ⟨P, rest⟩
  · simp only [ConLeche.natZeroOk, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨rfl, h.2⟩
  · simp [ConLeche.natZeroOk] at h

theorem natSuccOk_shape (h : ConLeche.natSuccOk (some (.ctorInfo v 0 1 ConLeche.natName)) = true) :
    v.levelParams = [] ∧
      v.type = .forallE (.const ConLeche.natName []) (.const ConLeche.natName []) := by
  obtain ⟨n, lps, ty⟩ := v
  rcases lps with _ | ⟨P, rest⟩
  · simp only [ConLeche.natSuccOk, Bool.and_eq_true] at h
    refine ⟨rfl, ?_⟩
    obtain ⟨-, h2⟩ := h
    split at h2
    · simp only [Bool.and_eq_true, beq_iff_eq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      first | rfl | assumption | simp_all
    · exact absurd h2 Bool.false_ne_true
  · simp [ConLeche.natSuccOk] at h

theorem stringTyOk_shape (h : ConLeche.stringTyOk (some (.axiomInfo v)) = true) :
    v.levelParams = [] ∧ v.type = .sort (.succ .zero) := by
  obtain ⟨n, lps, ty⟩ := v
  rcases lps with _ | ⟨P, rest⟩
  · simp only [ConLeche.stringTyOk, ConLeche.ConstantInfo.toConstantVal, Bool.and_eq_true,
      beq_iff_eq] at h
    exact ⟨rfl, h.2⟩
  · simp [ConLeche.stringTyOk, ConLeche.ConstantInfo.toConstantVal] at h

theorem byteArrayTyOk_shape (h : ConLeche.byteArrayTyOk (some (.axiomInfo v)) = true) :
    v.levelParams = [] ∧ v.type = .sort (.succ .zero) := by
  obtain ⟨n, lps, ty⟩ := v
  rcases lps with _ | ⟨P, rest⟩
  · simp only [ConLeche.byteArrayTyOk, ConLeche.ConstantInfo.toConstantVal, Bool.and_eq_true,
      beq_iff_eq] at h
    exact ⟨rfl, h.2⟩
  · simp [ConLeche.byteArrayTyOk, ConLeche.ConstantInfo.toConstantVal] at h

theorem uint8TyOk_shape (h : ConLeche.uint8TyOk (some (.axiomInfo v)) = true) :
    v.levelParams = [] ∧ v.type = .sort (.succ .zero) := by
  obtain ⟨n, lps, ty⟩ := v
  rcases lps with _ | ⟨P, rest⟩
  · simp only [ConLeche.uint8TyOk, ConLeche.ConstantInfo.toConstantVal, Bool.and_eq_true,
      beq_iff_eq] at h
    exact ⟨rfl, h.2⟩
  · simp [ConLeche.uint8TyOk, ConLeche.ConstantInfo.toConstantVal] at h

theorem uint8OfNatTyOk_shape (h : ConLeche.uint8OfNatTyOk (some (.axiomInfo v)) = true) :
    v.levelParams = [] ∧
      v.type = .forallE (.const ConLeche.natName []) (.const ConLeche.uint8Name []) := by
  obtain ⟨n, lps, ty⟩ := v
  rcases lps with _ | ⟨P, rest⟩
  · simp only [ConLeche.uint8OfNatTyOk, ConLeche.ConstantInfo.toConstantVal, Bool.and_eq_true] at h
    refine ⟨rfl, ?_⟩
    obtain ⟨-, h2⟩ := h
    split at h2
    · simp only [Bool.and_eq_true, beq_iff_eq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      first | rfl | assumption | simp_all
    · exact absurd h2 Bool.false_ne_true
  · simp [ConLeche.uint8OfNatTyOk, ConLeche.ConstantInfo.toConstantVal] at h

theorem stringOfByteArrayTyOk_shape (h : ConLeche.stringOfByteArrayTyOk (some (.axiomInfo v)) = true) :
    v.levelParams = [] ∧
      v.type = .forallE (.const ConLeche.byteArrayName [])
        (.forallE (.app (.const ConLeche.byteArrayIsValidUTF8Name []) (.bvar 0)) (.const ConLeche.stringName [])) := by
  obtain ⟨n, lps, ty⟩ := v
  rcases lps with _ | ⟨P, rest⟩
  · simp only [ConLeche.stringOfByteArrayTyOk, ConLeche.ConstantInfo.toConstantVal, Bool.and_eq_true,
      beq_iff_eq] at h
    exact ⟨rfl, h.2⟩
  · simp [ConLeche.stringOfByteArrayTyOk, ConLeche.ConstantInfo.toConstantVal] at h

end Shapes

/-- An empty decoded level-parameter list comes from an empty list of handles. -/
theorem decNs_nil {st : Store} {l : List Handle} (h : st.decNs l = some []) : l = [] := by
  unfold Store.decNs at h
  match l, h with
  | [], _ => rfl
  | p :: rest, h =>
    exfalso
    cases hp : st.decodeN p <;> cases hr : rest.mapM st.decodeN <;> simp [hp, hr] at h

section Arms
variable {s : RState} {cv : CValH} {v : ConLeche.ConstantVal}

end Arms

end ConLecheX86.Prove.F11.G4.LitShapeHit
