import ConLecheX86.Prove.F11.DpinsLemmas
import ConLecheX86.Prove.F11.DpinsDigits

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Pins

open ConLecheX86.Prove.F11

variable (T : TierI)

/-! ## 1. One generated name -/

/-! ## 2. The loops, one model step per iteration -/

section Loops

variable {α β : Type}

omit T in
theorem mapM_append_ok (f : α → RM β) (xs ys : List α) {σ0 σ1 σ2 : RState} {a b : List β}
    (h1 : xs.mapM f σ0 = .ok (a, σ1)) (h2 : ys.mapM f σ1 = .ok (b, σ2)) :
    (xs ++ ys).mapM f σ0 = .ok (a ++ b, σ2) := by
  rw [List.mapM_append]
  rw [RM.bind_ok h1, RM.bind_ok h2]
  rfl

omit T in
theorem mapM_take_succ (f : α → RM β) (l : List α) (i : Nat) (hi : i < l.length)
    {σ0 σi σj : RState} {acc : List β} {v : β}
    (h1 : (l.take i).mapM f σ0 = .ok (acc, σi)) (h2 : f l[i] σi = .ok (v, σj)) :
    (l.take (i + 1)).mapM f σ0 = .ok (acc ++ [v], σj) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
  refine mapM_append_ok f _ _ h1 ?_
  rw [List.mapM_cons, RM.bind_ok h2]
  rfl

omit T in
theorem mapM_ok_length (f : α → RM β) :
    ∀ (l : List α) {σ σ' : RState} {v : List β}, l.mapM f σ = .ok (v, σ') → v.length = l.length
  | [], σ, σ', v, h => by
    have : (Except.ok ([], σ) : Except Stop (List β × RState)) = .ok (v, σ') := h
    cases this; rfl
  | x :: l, σ, σ', v, h => by
    rw [List.mapM_cons] at h
    cases hx : f x σ with
    | error e => rw [RM.bind_err hx] at h; cases h
    | ok p =>
      obtain ⟨a, σ1⟩ := p
      rw [RM.bind_ok hx] at h
      cases hl : l.mapM f σ1 with
      | error e => rw [RM.bind_err hl] at h; cases h
      | ok q =>
        obtain ⟨b, σ2⟩ := q
        rw [RM.bind_ok hl] at h
        have : (Except.ok (a :: b, σ2) : Except Stop (List β × RState)) = .ok (v, σ') := h
        cases this
        simp [mapM_ok_length f l hl]

omit T in
theorem mapM_range_succ (f : Nat → RM β) (i : Nat) {σ0 σi σj : RState} {acc : List β} {v : β}
    (h1 : (List.range i).mapM f σ0 = .ok (acc, σi)) (h2 : f i σi = .ok (v, σj)) :
    (List.range (i + 1)).mapM f σ0 = .ok (acc ++ [v], σj) := by
  rw [List.range_succ]
  refine mapM_append_ok f _ _ h1 ?_
  rw [List.mapM_cons, RM.bind_ok h2]
  rfl

end Loops

/-! ## 3. The pure checks -/

omit T in
theorem lpsOk_of (p : BlockShape) (h : ∀ j (hj : j < p.recs.length),
    (p.recs[j]).cvR.lps = (if p.large then p.elim :: p.lps else p.lps)) : blockRecLpsOk p = true := by
  unfold blockRecLpsOk
  rw [List.all_eq_true]
  intro rc hrc
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrc
  have e := h j hj
  show (if p.large then (p.recs[j]).cvR.lps == p.elim :: p.lps else (p.recs[j]).cvR.lps == p.lps) = true
  cases hl : p.large <;> simp only [hl, ite_true, ite_false, Bool.false_eq_true] at e ⊢ <;> simp [e]

omit T in
theorem setOk_of {got want : List Handle} (hlen : got.length = want.length)
    (hw : ∀ n ∈ want, n ∈ got) (hg : ∀ n ∈ got, n ∈ want) :
    (got.length == want.length && want.all (fun n => got.contains n) && got.all (fun n => want.contains n)) =
      true := by
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem]
  exact ⟨⟨hlen, hw⟩, hg⟩

omit T in
theorem numCtorsOf_eq : ∀ ms : List MemberShape, numCtorsOf ms = (ms.map (·.ctors)).flatten.length
  | [] => rfl
  | m :: ms => by
    simp only [numCtorsOf, List.map_cons, List.flatten_cons, List.length_append, numCtorsOf_eq ms]

omit T in
theorem numCtors_eq (p : BlockShape) : p.numCtors = p.allCtors.length := numCtorsOf_eq p.members

/-! ## 4. The composition -/

omit T in
theorem ite_t {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) : ite c a b = a := by
  simp only [h, ite_true]

end ConLecheX86.Prove.F11.Pins
