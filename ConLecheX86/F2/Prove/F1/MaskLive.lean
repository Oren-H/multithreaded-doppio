import ConLecheX86.F2.Prove.F1.MaskNames
import ConLecheX86.Prove.F1.IdMaps
import ConLecheX86.M5.LinkSpec

open Kraken.X64

open ConLecheX86.Model
open ConLecheX86.Link.Parse (AllDec)
open ConLecheX86.Prove.F1.Apply (MapImg MapOK)

namespace ConLecheX86.F2.Prove.F1.Masks

variable {st : Store} {a : Array Handle} {cells : List (BitVec 32)}

theorem Live.ofE (h : ∀ i, cells.getD i 0#32 ≠ 0#32 → (cells.getD i 0#32).toNat ∈ a) (hd : AllDec st.decodeE a) : Live st cells := fun i hne => by
  obtain ⟨w, hw, -⟩ := node_e (hd _ (h i hne)); exact ⟨w, hw⟩

theorem Live.ofL (h : ∀ i, cells.getD i 0#32 ≠ 0#32 → (cells.getD i 0#32).toNat ∈ a) (hd : AllDec st.decodeL a) : Live st cells := fun i hne => by
  obtain ⟨w, hw, -⟩ := node_l (hd _ (h i hne)); exact ⟨w, hw⟩

/-- A word of a map without gaps that is not 0 is one of the values. -/
theorem mem_of_mapOK {M : MapImg} {n cap : Nat} (h : MapOK a M n cap) (i : Nat) (hne : M.cells.getD i 0#32 ≠ 0#32) : (M.cells.getD i 0#32).toNat ∈ a := by
  have hs := h.size
  rcases Nat.lt_or_ge i a.size with hi | hi
  · rw [h.cell i hi]; exact Array.getElem_mem hi
  · exact absurd (h.zero i (by omega)) hne

/-- **The expressions' map without gaps.** -/
theorem Live.mapE {M : MapImg} {n cap : Nat} (h : MapOK a M n cap) (hd : AllDec st.decodeE a) : Live st M.cells := .ofE (mem_of_mapOK h) hd

/-- **The levels' map without gaps.** -/
theorem Live.mapL {M : MapImg} {n cap : Nat} (h : MapOK a M n cap) (hd : AllDec st.decodeL a) : Live st M.cells := .ofL (mem_of_mapOK h) hd

end ConLecheX86.F2.Prove.F1.Masks
