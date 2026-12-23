import ConLecheX86.Prove.F11.Iota.PartsOfMem

open Kraken.X64

open X86WP X86WP.Heap SepProp

namespace ConLecheX86.Prove.F11.Iota.PartsOf

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

theorem segU32_append_left (A B : List (BitVec 64)) (j : Nat) (hj : j < 2 * A.length) :
    segU32 (A ++ B) j = segU32 A j := by
  unfold segU32
  have h : j / 2 < A.length := by omega
  have hg : (A ++ B).getD (j / 2) 0#64 = A.getD (j / 2) 0#64 := by
    first
      | rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
      | simp [List.getD, List.getElem?_append_left h]
      | exact List.getD_append _ _ _ _ h
  rw [hg]

/-- **A list in a middle piece** of the room's words. `hs`'s cells are the first `|hs|` u32 cells of `W`
(`hW`), and they fit in `W` (`hWlen`); then `hs` is a `SegList` of `A ++ W ++ B` (from `rt`) at the address of
`W`, `rt + 8 |A|`. -/
theorem segList_mid (rt : BitVec 64) (A W B : List (BitVec 64)) (hs : List Nat)
    (hrt : rt.toNat % 4 = 0)
    (hWlen : 4 * hs.length ≤ 8 * W.length)
    (hW : ∀ i (hi : i < hs.length), segU32 W i = hs[i]) :
    SegList rt (A ++ W ++ B) (rt.toNat + 8 * A.length) hs := by
  refine ⟨fun _ => ⟨by omega, by omega, ?_⟩, fun j hj => ?_⟩
  · simp only [List.length_append]; omega
  · rw [show (rt.toNat + 8 * A.length - rt.toNat) / 4 + j = 2 * A.length + j by omega, List.append_assoc,
      segU32_append, segU32_append_left W B j (by omega)]
    exact hW j hj

end ConLecheX86.Prove.F11.Iota.PartsOf
