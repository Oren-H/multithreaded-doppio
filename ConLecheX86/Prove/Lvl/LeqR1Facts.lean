import ConLecheX86.Prove.Lvl.LeqFacts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Prove.Lvl.LvlC ConLecheX86.Prove.Lvl.LeqModel

namespace ConLecheX86.Prove.Lvl.LeqR1

/-! ## The tag of a level view -/

/-! ## A node's children are nodes -/

/-- A handle that decodes is a node (`LArg`'s two clauses give a view). -/
theorem viewOf {st : Store} {h : Nat} (hd : (st.decodeL h).isSome) : ∃ v, st.viewL? h = some v := by
  rcases hs : st.decodeL h with _ | u
  · rw [hs] at hd; exact absurd hd (by simp)
  · cases u with
    | zero => exact ⟨_, decodeL_inv hs⟩
    | succ u1 => obtain ⟨a, hv, -⟩ := decodeL_inv hs; exact ⟨_, hv⟩
    | max u1 u2 => obtain ⟨a, b, hv, -⟩ := decodeL_inv hs; exact ⟨_, hv⟩
    | imax u1 u2 => obtain ⟨a, b, hv, -⟩ := decodeL_inv hs; exact ⟨_, hv⟩
    | param p => obtain ⟨nh, hv, -⟩ := decodeL_inv hs; exact ⟨_, hv⟩

/-! ## `taken` and `isParam` -/

/-! ## The tag byte a `cmpb` reads -/

end ConLecheX86.Prove.Lvl.LeqR1
