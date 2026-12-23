import ConLecheX86.Prove.F11.StreamClosedK
import ConLecheX86.Prove.F11.KCallees
import ConLecheX86.Prove.F5.SpineC
import ConLecheX86.Prove.F11.DreadRead
import ConLecheX86.Prove.F7.KFacts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Compose.Bridge.B22

open ConLecheX86.Prove.F11.Dread ConLecheX86.Prove.F11.WalkPureAux

/-! ## The model: M3a's handle readers are the pure readings -/

/-- M3a's `appFnS` is `appFnP` at a live node of a well-formed store. -/
theorem appFnS_eq {st : Store} (hwf : st.WF) (h : Handle) (hl : LiveX st h) :
    Red.appFnS st h = some (appFnP st h) := by
  obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hl
  cases w with
  | app f a =>
    obtain ⟨⟨hf, hf3⟩, -⟩ := kids hwf hv
    rw [Red.appFnS, appFnP_app hv (lt3 hf3)]
    simp only [hv, lt3 hf3, ↓reduceIte]
    exact appFnS_eq hwf f hf
  | _ =>
    rw [Red.appFnS, appFnP_not (by intro f a h; cases h.symm.trans hv)]
    simp only [hv]
termination_by h
decreasing_by exact lt3 hf3

/-- M3a's `numArgsS h n` is `n` plus the length of `appArgsP` at a live node of a well-formed store. -/
theorem numArgsS_eq {st : Store} (hwf : st.WF) (h : Handle) (n : Nat) (hl : LiveX st h) :
    Red.numArgsS st h n = some (n + (appArgsP st h).length) := by
  obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hl
  cases w with
  | app f a =>
    obtain ⟨⟨hf, hf3⟩, -⟩ := kids hwf hv
    rw [Red.numArgsS, appArgsP_app hv (lt3 hf3)]
    simp only [hv, lt3 hf3, ↓reduceIte]
    rw [numArgsS_eq hwf f (n + 1) hf, List.length_append, List.length_singleton]
    congr 1
    omega
  | _ =>
    rw [Red.numArgsS, appArgsP_not (by intro f a h; cases h.symm.trans hv)]
    simp only [hv, List.length_nil, Nat.add_zero]
termination_by h
decreasing_by exact lt3 hf3

/-! ## The frame: the knot's cells besides the arena words -/

open ConLecheX86.Prove.F11.StreamClosedK (storeRest kRest kgeom_refl meets_refine_res)

/-- The knot's pre is the arena words beside the frame. -/
theorem pre_split {V : KView} {S B r15 : BitVec 64} (h15 : r15 = B) (x : KImg V) (W : SepProp) :
    KCells V S B x ∗ W ⊢ (r15 ↦₆₄* x.img.ws) ∗ (storeRest S x.img ∗ kRest V S B x ∗ W) := by
  rw [h15]
  have e : KCells V S B x = ((B ↦₆₄* x.img.ws) ∗ storeRest S x.img) ∗ kRest V S B x := by
    simp only [KCells, StoreCells, storeRest, kRest, sepConj_assoc]
  rw [e, sepConj_assoc, sepConj_assoc]
  exact entails_refl _

/-- The arena words beside the frame are the knot's cells. -/
theorem post_join {V : KView} {S B r15 : BitVec 64} (h15 : r15 = B) (x : KImg V) (W : SepProp) :
    (r15 ↦₆₄* x.img.ws) ∗ (storeRest S x.img ∗ kRest V S B x ∗ W) ⊢ KCells V S B x ∗ W := by
  rw [h15]
  have e : KCells V S B x = ((B ↦₆₄* x.img.ws) ∗ storeRest S x.img) ∗ kRest V S B x := by
    simp only [KCells, StoreCells, storeRest, kRest, sepConj_assoc]
  rw [e, sepConj_assoc, sepConj_assoc]
  exact entails_refl _

/-! ## The bridge -/

variable [XHost]

end ConLecheX86.Compose.Bridge.B22
