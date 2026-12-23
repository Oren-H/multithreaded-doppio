import ConLecheX86.Prove.F11.CcvBridge
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F11.G4.Calls

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost MemRd)
open ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F9.Arms (CcvI HOK calleeNeed)

namespace ConLecheX86.Prove.F11

/-! ## Small lemmas: the arena's word count, the view behind a decode, `liftC` -/

/-- A handle that decodes is a view of the store (`decodeE` matches on `viewE?` and answers `none` without one). -/
theorem liveE_of_decodeE {st : Store} {h : Handle} (hd : (st.decodeE h).isSome) : LiveE st h := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hd
  rw [Store.decodeE.eq_def] at he
  cases hv : st.viewE? h with
  | none => rw [hv] at he; simp at he
  | some v => simp [LiveE, hv]

/-- **Four existentials and a frame**: a knot form's post is four `∃∗` over a pure part and the cells, and a
transfer hands the caller's own cells over as a frame beside it. -/
theorem exists4_frame {α β γ δ : Type} {P : α → β → γ → δ → SepProp} {F Q : SepProp}
    (h : ∀ a b c e, P a b c e ∗ F ⊢ Q) :
    (∃∗ a, ∃∗ b, ∃∗ c, ∃∗ e, P a b c e) ∗ F ⊢ Q := by
  rw [sepExists_sepConj]
  refine sepExists_elim fun a => ?_
  rw [sepExists_sepConj]
  refine sepExists_elim fun b => ?_
  rw [sepExists_sepConj]
  refine sepExists_elim fun c => ?_
  rw [sepExists_sepConj]
  exact sepExists_elim fun e => h a b c e

/-- The pure part of a knot form's post, with the caller's own cells beside it as a frame. -/
theorem pure_elim_frame {φ : Prop} {P F Q : SepProp} (h : φ → P ∗ F ⊢ Q) : (⌜φ⌝ ∗ P) ∗ F ⊢ Q := by
  rw [sepConj_assoc]
  exact pure_elim h

/-- A core call that answered, written back into the declaration state (the converse of `liftC_ok`). -/
theorem liftC_of_ok {C : CoreI} {α : Type} {m : WM C.CS α} {σ : DS C} {v : α} {c' : C.CS}
    (h : m σ.core = .ok (v, c')) : liftC C m σ = .ok (v, { σ with core := c' }) := by
  unfold liftC
  rw [h]

section Eight

variable [XHost] (T : TierI)

/-! ## `infer` -/

/-! ## `env_find` -/

end Eight

end ConLecheX86.Prove.F11
