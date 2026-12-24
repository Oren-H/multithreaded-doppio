-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.Prove.F11.DpinsLemmas
import ConLecheX86.M4a.PinnedLink

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.LitShapeHitList

open ConLecheX86.Prove.F11

/-! ## 1. The shapes con-leche's guards accept -/

theorem listTyOk_shape {v : ConstantVal} (h : ConLeche.listTyOk (some (.axiomInfo v)) = true) :
    ∃ P, v.levelParams = [P] ∧
      v.type = .forallE (.sort (.succ (.param P))) (.sort (.succ (.param P))) := by
  obtain ⟨n, lps, ty⟩ := v
  rcases lps with _ | ⟨P, _ | ⟨Q, rest⟩⟩
  · simp [ConLeche.listTyOk, ConLeche.ConstantInfo.toConstantVal] at h
  · simp only [ConLeche.listTyOk, ConLeche.ConstantInfo.toConstantVal] at h
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨P, rfl, by first | rfl | assumption | simp_all⟩
    · exact absurd h Bool.false_ne_true
  · simp [ConLeche.listTyOk, ConLeche.ConstantInfo.toConstantVal] at h

theorem listNilTyOk_shape {v : ConstantVal} (h : ConLeche.listNilTyOk (some (.axiomInfo v)) = true) :
    ∃ P, v.levelParams = [P] ∧
      v.type = .forallE (.sort (.succ (.param P))) (.app (.const listName [.param P]) (.bvar 0)) := by
  obtain ⟨n, lps, ty⟩ := v
  rcases lps with _ | ⟨P, _ | ⟨Q, rest⟩⟩
  · simp [ConLeche.listNilTyOk, ConLeche.ConstantInfo.toConstantVal] at h
  · simp only [ConLeche.listNilTyOk, ConLeche.ConstantInfo.toConstantVal] at h
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨P, rfl, by first | rfl | assumption | simp_all⟩
    · exact absurd h Bool.false_ne_true
  · simp [ConLeche.listNilTyOk, ConLeche.ConstantInfo.toConstantVal] at h

theorem listConsTyOk_shape {v : ConstantVal} (h : ConLeche.listConsTyOk (some (.axiomInfo v)) = true) :
    ∃ P, v.levelParams = [P] ∧
      v.type = .forallE (.sort (.succ (.param P)))
        (.forallE (.bvar 0)
          (.forallE (.app (.const listName [.param P]) (.bvar 1))
            (.app (.const listName [.param P]) (.bvar 2)))) := by
  obtain ⟨n, lps, ty⟩ := v
  rcases lps with _ | ⟨P, _ | ⟨Q, rest⟩⟩
  · simp [ConLeche.listConsTyOk, ConLeche.ConstantInfo.toConstantVal] at h
  · simp only [ConLeche.listConsTyOk, ConLeche.ConstantInfo.toConstantVal] at h
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
      exact ⟨P, rfl, by first | rfl | assumption | simp_all⟩
    · exact absurd h Bool.false_ne_true
  · simp [ConLeche.listConsTyOk, ConLeche.ConstantInfo.toConstantVal] at h

theorem arrayTyOk_eq (c : Option ConstantInfo) : ConLeche.arrayTyOk c = ConLeche.listTyOk c := rfl

theorem arrayMkTyOk_shape {v : ConstantVal} (h : ConLeche.arrayMkTyOk (some (.axiomInfo v)) = true) :
    ∃ P, v.levelParams = [P] ∧
      v.type = .forallE (.sort (.succ (.param P)))
        (.forallE (.app (.const listName [.param P]) (.bvar 0))
          (.app (.const arrayName [.param P]) (.bvar 1))) := by
  obtain ⟨n, lps, ty⟩ := v
  rcases lps with _ | ⟨P, _ | ⟨Q, rest⟩⟩
  · simp [ConLeche.arrayMkTyOk, ConLeche.ConstantInfo.toConstantVal] at h
  · simp only [ConLeche.arrayMkTyOk, ConLeche.ConstantInfo.toConstantVal] at h
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
      exact ⟨P, rfl, by first | rfl | assumption | simp_all⟩
    · exact absurd h Bool.false_ne_true
  · simp [ConLeche.arrayMkTyOk, ConLeche.ConstantInfo.toConstantVal] at h

theorem byteArrayMkTyOk_shape {v : ConstantVal}
    (h : ConLeche.byteArrayMkTyOk (some (.axiomInfo v)) = true) :
    v.levelParams = [] ∧
      v.type = .forallE (.app (.const arrayName [.zero]) (.const uint8Name [])) (.const byteArrayName []) := by
  obtain ⟨n, lps, ty⟩ := v
  simp only [ConLeche.byteArrayMkTyOk, ConLeche.ConstantInfo.toConstantVal, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simpa using h1, ?_⟩
  split at h2
  · simp only [Bool.and_eq_true, beq_iff_eq] at h2
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h2
    first | rfl | assumption | simp_all
  · exact absurd h2 Bool.false_ne_true

/-! ## 2. Decodes of one-element lists -/

theorem decNs_single {st : Store} {l : List Handle} {P : Name} (h : st.decNs l = some [P]) :
    ∃ p, l = [p] ∧ st.decodeN p = some P := by
  unfold Store.decNs at h
  match l, h with
  | [], h => simp at h
  | [p], h =>
    refine ⟨p, rfl, ?_⟩
    cases hp : st.decodeN p with
    | none => simp [hp] at h
    | some x =>
      simp [hp] at h
      first | (rw [h]) | (subst h; rfl) | simp_all
  | p :: q :: rest, h =>
    exfalso
    cases hp : st.decodeN p <;> cases hq : st.decodeN q <;> cases hr : rest.mapM st.decodeN <;>
      simp [hp, hq, hr] at h

theorem decodeLList_single {st : Store} {hs : List Handle} {u : Level} (h : st.decodeLList hs = some [u]) :
    ∃ h0, hs = [h0] ∧ st.decodeL h0 = some u := by
  match hs, h with
  | [], h => simp [Store.decodeLList] at h
  | [h0], h =>
    refine ⟨h0, rfl, ?_⟩
    simp only [Store.decodeLList] at h
    obtain ⟨x, y, hx, hy, he⟩ := ConLecheX86.Link.opt2_eq_some.mp h
    cases hy
    rw [hx]
    simpa using he
  | h0 :: h1 :: rest, h =>
    exfalso
    simp only [Store.decodeLList] at h
    obtain ⟨x, y, -, hy, he⟩ := ConLecheX86.Link.opt2_eq_some.mp h
    obtain ⟨x', y', -, -, he'⟩ := ConLecheX86.Link.opt2_eq_some.mp hy
    subst he'
    simp at he

theorem decNs_nil {st : Store} {l : List Handle} (h : st.decNs l = some []) : l = [] := by
  unfold Store.decNs at h
  match l, h with
  | [], _ => rfl
  | p :: rest, h =>
    exfalso
    cases hp : st.decodeN p <;> cases hr : rest.mapM st.decodeN <;> simp [hp, hr] at h

theorem decodeLList_nil {st : Store} {hs : List Handle} (h : st.decodeLList hs = some []) : hs = [] := by
  match hs, h with
  | [], _ => rfl
  | h0 :: rest, h =>
    exfalso
    simp only [Store.decodeLList] at h
    obtain ⟨x, y, -, -, he⟩ := ConLecheX86.Link.opt2_eq_some.mp h
    simp at he

/-! ## 3. The model's reads at `T.I` -/

variable (T : TierI)

/-! ## 5. The guards of `List`, `Array` and `ByteArray.mk` -/

end ConLecheX86.Prove.F11.G4.LitShapeHitList
