import ConLecheX86Text.Checker5
import ConLecheX86.Isa.RoImage

open Kraken.X64

open X86WP X86WP.Heap X86WP.Heap.SepProp
open ConLecheX86.Check ConLecheX86.Engine.RoImage

namespace ConLecheX86.Compose.RoSplit

/-- **THE ONE MOVE**: a directive list whose `i`-th directive is the label `l` splits into
`pre ++ (.label l :: run) ++ post`, with `run` the `m` directives after the label, `pre` the `i` before it and
`post` the rest; `pre.length` is the label's own index. No list is walked. -/
theorem split_at_label {ro : Program} {l : Kraken.Label} {i : Nat} (m : Nat)
    (hlab : ro[i]? = some (.label l)) :
    ro = ro.take i ++ (.label l :: (ro.drop (i + 1)).take m) ++ ro.drop (i + 1 + m) ∧
      (ro.take i).length = i := by
  obtain ⟨hi, he⟩ := List.getElem_of_getElem? hlab
  refine ⟨?_, by rw [List.length_take]; omega⟩
  have h1 : ro.drop i = .label l :: ro.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons hi, he]
  have h2 : ro.drop (i + 1) = (ro.drop (i + 1)).take m ++ ro.drop (i + 1 + m) := by
    rw [← List.drop_drop (i := m) (j := i + 1), List.take_append_drop]
  calc ro = ro.take i ++ ro.drop i := (List.take_append_drop i ro).symm
    _ = ro.take i ++ (.label l :: ((ro.drop (i + 1)).take m ++ ro.drop (i + 1 + m))) := by
        rw [h1, ← h2]
    _ = ro.take i ++ (.label l :: (ro.drop (i + 1)).take m) ++ ro.drop (i + 1 + m) := by
        rw [List.append_assoc, List.cons_append]

/-- The label's own index is its address in the host (`label_ro` at the split of the move). -/
theorem label_addr [Host] {ro : Program} {k1 i : Nat} (m : Nat) (hro : Code ro k1) {l : Kraken.Label}
    (hlab : ro[i]? = some (.label l)) : Kraken.Labels.label! l = Host.addrOf (k1 + i) := by
  obtain ⟨hsplit, hlen⟩ := split_at_label m hlab
  have hcons : ro = ro.take i ++ .label l :: ((ro.drop (i + 1)).take m ++ ro.drop (i + 1 + m)) :=
    hsplit.trans (by rw [List.append_assoc, List.cons_append])
  rw [label_ro (ro := ro) (k1 := k1) hro hcons, hlen]

/-- **The text's image at a group label, as an equality**: the group's bytes at the label's address, the rest
of the image as the frame. The group's own contents play no part. -/
theorem image_at_label [Host] {code ro : Program} {k0 k1 i : Nat} (m : Nat) (hro : Code ro k1)
    (hdata : ∀ d ∈ ro, isInstrDir d = false) {l : Kraken.Label} (hlab : ro[i]? = some (.label l)) :
    textImage code ro k0 k1 =
      ((Kraken.Labels.label! l).toBitVec ↦ᵣ
          runBytes (fun j => Host.addrOf (k1 + j)) ((ro.drop (i + 1)).take m) (i + 1)) ∗
        (imageFrom (fun j => Host.addrOf (k0 + j)) code 0 ∗
          imageFrom (fun j => Host.addrOf (k1 + j)) (ro.take i) 0 ∗
          imageFrom (fun j => Host.addrOf (k1 + j)) (ro.drop (i + 1 + m))
            (i + (((ro.drop (i + 1)).take m).length + 1))) := by
  obtain ⟨hsplit, hlen⟩ := split_at_label m hlab
  have hrun : runBytes (fun j => Host.addrOf (k1 + j)) (.label l :: (ro.drop (i + 1)).take m) i =
      runBytes (fun j => Host.addrOf (k1 + j)) ((ro.drop (i + 1)).take m) (i + 1) := by
    rw [runBytes_cons]; rfl
  have heq := textImage_split (code := code) (k0 := k0) hro hdata hsplit
  rw [heq, hlen, label_addr m hro hlab, hrun, List.length_cons]

end ConLecheX86.Compose.RoSplit
