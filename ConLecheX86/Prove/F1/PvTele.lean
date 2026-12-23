import ConLecheX86.Prove.F1.ValBase
import ConLecheX86.Prove.Store.Views
import ConLecheX86Text.F1Ind
import ConLecheX86.M1.LinkBase

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F1.PvTele

open ConLecheX86.Prove.F1

/-- What a return gives: the binder count in `rax`, the sort flag in `rdx`. -/
def TeleRes (st : Store) (h : Nat) (rax rdx : BitVec 64) : Prop :=
  ∃ len, piTeleLenH st h 0 = .ok len ∧ rax.toNat = len ∧
    ((rdx = 1#64 ∧ piSortTeleLenH st h 0 = .ok (some len)) ∨ (rdx = 0#64 ∧ piSortTeleLenH st h 0 = .ok none))

/-! ## The store side: a live expression node, its tag byte, the body handle of a `forallE` -/

/-- A view of an expression node is an entry of the node map. -/
theorem viewE_entry {st : Store} {h : Nat} {e : NodeE} (hv : st.viewE? h = some e) :
    ∃ ent, st.nodes[h]? = some ent ∧ ent.node = .e e := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hnode⟩ := hn
  exact ⟨ent, he, hnode⟩

theorem tag_eq7 {e : NodeE} (h : BitVec.ofNat 32 (tagOf (.e e)) = 7#32) : ∃ ty b, e = .forallE ty b := by
  cases e <;> simp only [tagOf] at h <;> first | exact ⟨_, _, rfl⟩ | exact absurd h (by decide)

theorem tag_ne7 {e : NodeE} (h : (BitVec.ofNat 32 (tagOf (.e e)) == 7#32) = false) :
    ∀ ty b, e ≠ .forallE ty b := by
  intro ty b he; subst he; simp only [tagOf] at h; exact absurd h (by decide)

/-- The children of a live `forallE` node are below it, and its body is a live expression node (`WF.decodes`). -/
theorem forall_kids {st : Store} (hwf : st.WF) {h ty b : Nat} (hv : st.viewE? h = some (.forallE ty b)) :
    ty < h ∧ b < h ∧ (st.viewE? b).isSome := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  have hE' := hE
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE'
  obtain ⟨et, eb, -, hb, rfl⟩ := ConLecheX86.Link.opt2_eq_some.1 hE'
  obtain ⟨ty', b', hv', hty, hbb, -, hdb⟩ := ConLecheX86.Link.decodeE_forallE_inv hE
  rw [hv] at hv'
  cases hv'
  refine ⟨hty, hbb, ?_⟩
  have hd : (st.decodeE b).isSome := by rw [hb]; rfl
  rw [Store.decodeE.eq_def] at hd
  cases hvb : st.viewE? b with
  | none => rw [hvb] at hd; simp at hd
  | some _ => rfl

theorem tele_step {st : Store} {h ty b k : Nat} (hv : st.viewE? h = some (.forallE ty b)) (hb : b < h) :
    piTeleLenH st h k = piTeleLenH st b (k + 1) := by
  rw [piTeleLenH, hv]
  simp [hb]

theorem sort_step {st : Store} {h ty b k : Nat} (hv : st.viewE? h = some (.forallE ty b)) (hb : b < h) :
    piSortTeleLenH st h k = piSortTeleLenH st b (k + 1) := by
  rw [piSortTeleLenH, hv]
  simp [hb]

/-- At a node that is not a `forallE`: the count is the accumulator; the flag `cmpl $3; setz; movzx` computes is
`1` exactly for a `sort`. -/
theorem tele_end {st : Store} {h hh i : Nat} {e : NodeE} {rax : BitVec 64} (hv : st.viewE? hh = some e)
    (hne : ∀ ty b, e ≠ .forallE ty b) (hax : rax.toNat = i)
    (he1 : piTeleLenH st h 0 = piTeleLenH st hh i) (he2 : piSortTeleLenH st h 0 = piSortTeleLenH st hh i) :
    TeleRes st h rax
      (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 8 (BitVec.ofNat 32 (tagOf (.e e)) == 3#32).toNat))) := by
  refine ⟨i, ?_, hax, ?_⟩
  · rw [he1, piTeleLenH, hv]
    cases e with
    | forallE ty b => exact absurd rfl (hne ty b)
    | _ => rfl
  · rw [he2, piSortTeleLenH, hv]
    cases e with
    | forallE ty b => exact absurd rfl (hne ty b)
    | sort u => exact Or.inl ⟨by simp only [tagOf] <;> decide, rfl⟩
    | _ => exact Or.inr ⟨by simp only [tagOf] <;> decide, rfl⟩

/-! ## Machine-level helpers: narrow loads inside a word of the arena -/

variable [XHost]

inductive Cut | entry | loop

end ConLecheX86.Prove.F1.PvTele
