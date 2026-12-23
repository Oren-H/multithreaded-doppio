import ConLecheX86.F2.Compose.Bridge.MakerLeaf
import ConLecheX86.F2.Compose.Bridge.KWofRm
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.FamForm

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Bridge.G4MkSort

theorem liveL_of_decodeL {st : Store} {h : Handle} (hd : (st.decodeL h).isSome) :
    ConLecheX86.Prove.F11.Leaf.LiveL st h := by
  unfold ConLecheX86.Prove.F11.Leaf.LiveL
  cases hv : st.viewL? h with
  | none => rw [Store.decodeL, hv] at hd; simp at hd
  | some v => rfl

variable [XHost]

theorem g4MkSortK_of_leaf (T : ConLecheX86.F2.Prove.F11.TierI) {nd : Nat} {entry : Int64}
    (h : (ConLecheX86.F2.Prove.F11.Leaf.mkSortK T nd).Meets 0 entry) :
    (ConLecheX86.F2.Prove.F11.G4.mkSortK T nd).Meets 0 entry := by
  unfold ConLecheX86.F2.Prove.F11.Leaf.mkSortK at h
  unfold ConLecheX86.F2.Prove.F11.G4.mkSortK
  refine ConLecheX86.F2.Compose.Bridge.B70.rmC_reindex _ _ _ _
    (fun x : ConLecheX86.Prove.F11.G4.U1 => (⟨x.u⟩ : ConLecheX86.Prove.F7.N1))
    ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro σ x t hr
    exact ⟨hr.1, liveL_of_decodeL hr.2⟩
  · intro _ _ _ hs
    exact hs
  · intro _
    rfl
  · intro _ hx
    exact hx
  · exact Nat.le_refl _
  · intro _ _ _
    rfl

end ConLecheX86.F2.Compose.Bridge.G4MkSort
