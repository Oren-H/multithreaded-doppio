module

public import ConLecheStatement.Text

open Kraken.X64

/-!
# Deciding the closed-text clause of a large text

The clause `ConLecheX86.Check.V2.ClosedText` (`ConLecheStatement.Text`) is decidable, and for a small text one
`decide +kernel` proves it. For a text of tens of thousands of directives one `decide` does not end: the two label
fields compare every pair of labels, and the form gate is one evaluation over the whole text. This module gives a way
that ends:

* the two label fields by a SORT on a number key: `encB` writes a label's UTF-8 bytes as one number, `sortF` sorts by
  it (a merge sort with fuel; ANY fuel gives a permutation, so no proof about the fuel is needed), `strictB` checks
  that the keys of the sorted labels strictly increase (so no label is defined twice), and `subB` walks the sorted
  uses against the sorted labels and compares the strings where the keys meet (so every use is a label). The soundness
  theorems `nodup_of_strictB` and `mem_of_subB` say what a `true` of each means; nothing here is trusted beyond Lean's
  kernel evaluating the two Boolean functions on the concrete text;
* the form gate by file: `formsNamedB_append` splits it along the `++` of the text's files.

`closedText_of` puts the pieces together into `V2.ClosedText`. Nothing here is part of the statement.
-/

@[expose] public section

namespace ConLecheX86.Check.Closed

open ConLecheX86.Check

/-- A label's UTF-8 bytes as one number: a leading 1, then base 256. -/
def encB (s : String) : Nat := s.toByteArray.data.toList.foldl (fun n b => n * 256 + b.toNat) 1

/-- A label with its key. -/
abbrev K := Nat × String

/-- Merge by key, with fuel: any fuel gives a permutation of the two lists (`mergeF_perm`); enough fuel gives a
sorted merge of two sorted lists. -/
def mergeF : Nat → List K → List K → List K
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | n + 1, x :: xs, y :: ys => if x.1 ≤ y.1 then x :: mergeF n xs (y :: ys) else y :: mergeF n (x :: xs) ys

/-- Merge sort by key, with fuel for the depth (`sortF_perm`: a permutation at any fuel). -/
def sortF : Nat → List K → List K
  | 0, l => l
  | n + 1, l => if l.length ≤ 1 then l else
      mergeF l.length (sortF n (l.take (l.length / 2))) (sortF n (l.drop (l.length / 2)))

/-- The labels with their keys, sorted by key (fuel 24: up to 2^24 labels are sorted fully). -/
def keyed (L : List String) : List K := sortF 24 (L.map fun s => (encB s, s))

/-- The keys of adjacent elements strictly increase. -/
def strictB : List K → Bool
  | a :: b :: t => decide (a.1 < b.1) && strictB (b :: t)
  | _ => true

/-- Drop the elements whose key is below `a`. -/
def dropLt (a : Nat) : List K → List K
  | [] => []
  | (b, t) :: ls => if b < a then dropLt a ls else (b, t) :: ls

/-- Every string of the first list is a string of the second (both sorted by key, the first walked once). -/
def subB : List K → List K → Bool
  | [], _ => true
  | (a, s) :: us, ls => match dropLt a ls with
    | (_, t) :: _ => (s == t) && subB us (dropLt a ls)
    | [] => false

theorem mergeF_perm : ∀ (n : Nat) (xs ys : List K), (mergeF n xs ys).Perm (xs ++ ys)
  | 0, xs, ys => by simp only [mergeF]; exact List.Perm.refl _
  | _ + 1, [], ys => by simp only [mergeF, List.nil_append]; exact List.Perm.refl _
  | _ + 1, x :: xs, [] => by simp only [mergeF, List.append_nil]; exact List.Perm.refl _
  | n + 1, x :: xs, y :: ys => by
    simp only [mergeF]
    split
    · exact List.Perm.cons x (mergeF_perm n xs (y :: ys))
    · exact (List.Perm.cons y (mergeF_perm n (x :: xs) ys)).trans List.perm_middle.symm

theorem sortF_perm : ∀ (n : Nat) (l : List K), (sortF n l).Perm l
  | 0, l => by simp only [sortF]; exact List.Perm.refl _
  | n + 1, l => by
    simp only [sortF]
    split
    · exact List.Perm.refl _
    · have h := (mergeF_perm l.length (sortF n (l.take (l.length / 2))) (sortF n (l.drop (l.length / 2)))).trans
        ((sortF_perm n _).append (sortF_perm n _))
      rwa [List.take_append_drop] at h

theorem keyed_perm (L : List String) : (keyed L).Perm (L.map fun s => (encB s, s)) :=
  sortF_perm 24 _

theorem strictB_pairwise : ∀ {l : List K}, strictB l = true → l.Pairwise (fun a b => a.1 < b.1)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    simp only [strictB, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := strictB_pairwise h.2
    refine List.Pairwise.cons ?_ ih
    intro c hc
    cases hc with
    | head => exact h.1
    | tail _ hc' => exact Nat.lt_trans h.1 (List.rel_of_pairwise_cons ih hc')

/-- **No label twice**: a `true` of `strictB` on the sorted labels gives `Nodup`. -/
theorem nodup_of_strictB {L : List String} (h : strictB (keyed L) = true) : L.Nodup := by
  have hn : (keyed L).Nodup := (strictB_pairwise h).imp fun {a b} hab heq => by
    subst heq; exact Nat.lt_irrefl _ hab
  exact List.Pairwise.of_map (fun s => (encB s, s)) (fun a b hab heq => hab (by rw [heq]))
    ((keyed_perm L).nodup_iff.mp hn)

theorem mem_of_mem_dropLt {a : Nat} : ∀ {ls : List K} {x : K}, x ∈ dropLt a ls → x ∈ ls
  | [], _, h => by simp [dropLt] at h
  | (b, t) :: ls, x, h => by
    simp only [dropLt] at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_of_mem_dropLt h)
    · exact h

theorem subB_sound : ∀ {us ls : List K}, subB us ls = true → ∀ u ∈ us, ∃ v ∈ ls, u.2 = v.2
  | [], _, _, _, hu => absurd hu List.not_mem_nil
  | (a, s) :: us, ls, h, u, hu => by
    simp only [subB] at h
    split at h
    · rename_i b t ls' heq
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      cases hu with
      | head => exact ⟨(b, t), mem_of_mem_dropLt (heq ▸ List.mem_cons_self), h.1⟩
      | tail _ hu' =>
        obtain ⟨v, hv, he⟩ := subB_sound h.2 u hu'
        exact ⟨v, mem_of_mem_dropLt hv, he⟩
    · exact absurd h Bool.false_ne_true

/-- **Every use is a label**: a `true` of `subB` on the sorted uses and labels gives the inclusion. -/
theorem mem_of_subB {U L : List String} (h : subB (keyed U) (keyed L) = true) : ∀ u ∈ U, u ∈ L := by
  intro u hu
  have hu' : (encB u, u) ∈ keyed U := (keyed_perm U).mem_iff.mpr (List.mem_map_of_mem hu)
  obtain ⟨v, hv, he⟩ := subB_sound h _ hu'
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ((keyed_perm L).mem_iff.mp hv)
  have : u = w := he
  exact this ▸ hw

/-- The form gate splits along `++`. -/
theorem formsNamedB_append (a b : Program) :
    V2.formsNamedB (a ++ b) = (V2.formsNamedB a && V2.formsNamedB b) := by
  simp only [V2.formsNamedB, List.all_append]

/-- **The closed-text clause from its decided pieces.** -/
theorem closedText_of {code ro : Program}
    (hU : subB (keyed (Program.usedLabels (code ++ ro))) (keyed (Kraken.Program.labels (code ++ ro))) = true)
    (hN : strictB (keyed (Kraken.Program.labels (code ++ ro))) = true)
    (hR : ∀ d ∈ ro, isInstrDir d = false)
    (hS : ((code ++ ro).map minSize).sum ≤ 2 ^ 40)
    (hF : V2.formsNamedB code = true) :
    V2.ClosedText code ro :=
  ⟨⟨mem_of_subB hU, nodup_of_strictB hN, hR, hS⟩, hF⟩

/-- **`closed_text S.code`**: proves `V2.ClosedText S.code S.rodata` for a text module `S` of the reader, at
any text cut: the five pieces of `closedText_of`, each by the kernel, the form gate split along the `++` of the
text's files (`S.code` is a balanced `++` of the `S.fn.<file>`). -/
macro "closed_text " code:ident : tactic => `(tactic| (
  refine ConLecheX86.Check.Closed.closedText_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  delta $code
  try simp only [List.append_eq, ConLecheX86.Check.Closed.formsNamedB_append, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel))

end ConLecheX86.Check.Closed
