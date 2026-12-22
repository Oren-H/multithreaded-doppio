import ConLecheX86.Prove.F11.ReplacePure
import ConLecheX86.Prove.Walk.LiftModel
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.M3k.Model

namespace ConLecheX86.Prove.F11.Replace

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Link
open ConLecheX86.Prove.Walk

/-! ## 1. Unfolding facts -/

section Unfold

variable (names : List Handle) (us : Handle) (b n : Nat)

/-- The leaf kinds `rapp` returns unchanged: a bound or free variable, a sort, a literal. -/
def LeafR : NodeE → Prop
  | .bvar _ | .fvar _ _ | .sort _ | .natLit _ | .strLit _ => True
  | _ => False

theorem rapp_leaf {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) (hl : LeafR v) :
    rapp names us b n h st = some (h, st) := by
  rw [rapp, hv]
  cases v <;> first | rfl | exact False.elim hl

end Unfold

/-! ## 2. `phAppS` reads only -/

section Reads

variable (b : Nat)

end Reads

/-! ## The descents of `rapp` in one form (one, two, three children, then the intern) -/

section Desc

end Desc

/-! ## `rapp`'s compound cases in the descent form -/

section DescForms

variable (names : List Handle) (us : Handle) (b n : Nat)

end DescForms

/-! ## 3. GROWS -/

section Grows

variable (names : List Handle) (us : Handle) (b n : Nat)

/-- The expression children of a node of a well-formed store are below it (`Store.WF.kids_lt`). -/
theorem kid_lt {st : Store} (hwf : st.WF) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) {c : Handle}
    (hc : c ∈ (Node.e v).kids) : c < h :=
  hwf.kids_lt (node?_of_viewE hv) c hc

end Grows

/-! ## 4. REWALK -/

section Rewalk

variable (names : List Handle) (us : Handle) (b n : Nat)

end Rewalk

/-! ## 5. The link to M4b: the reads, at any state with an `IndCtx` -/

section LinkRead

variable {σ : Type} [IndCtx σ]

end LinkRead

/-! ## 5. The link to M4b at `RState` -/

section LinkR

variable (names : List Handle) (us : Handle) (b n : Nat)
variable (I : IndCtx RState) (hs : ∀ s, I.store s = s.store) (hss : ∀ s st, I.setStore s st = { s with store := st })

end LinkR

end ConLecheX86.Prove.F11.Replace
