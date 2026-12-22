import ConLecheX86.Hand.PinTie.GridDefs
import ConLecheX86.Hand.PinTie.Len

namespace ConLecheX86.Hand.PinTie

pin_grid pinGrid

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
/-- The chunks of the pin grid, joined, are `buf5P`. -/
theorem pinGrid_eq : pinGrid = buf5P := by
  delta pinGrid pinGrid.chunks buf5P dump0 dump1 dump2 dump3 dump4
  simp only [List.flatten_cons, List.flatten_nil, List.append_assoc, List.append_nil, List.append_eq,
    take_append_drop_append]

/-- The first 4,413,142 bytes of `buf5P` are the five dumps, each after its 8-byte length. -/
theorem buf5P_take : buf5P.take 4413142 = buf5 dump0 dump1 dump2 dump3 dump4 := by
  have hX : (le8 888702 ++ (dump0 ++ (le8 887492 ++ (dump1 ++ (le8 930374 ++ (dump2 ++ (le8 853327 ++ (dump3 ++ (le8 853207 ++ dump4))))))))).length = 4413142 := by
    simp only [List.length_append, len_v0, len_v1, len_v2, len_v3, len_v4, le8, List.length_map, List.length_range]
  have hP : buf5P = (le8 888702 ++ (dump0 ++ (le8 887492 ++ (dump1 ++ (le8 930374 ++ (dump2 ++ (le8 853327 ++ (dump3 ++ (le8 853207 ++ dump4))))))))) ++ pad2 := by
    simp only [buf5P, List.append_assoc]
  rw [hP, List.take_left' hX, buf5, len_v0, len_v1, len_v2, len_v3, len_v4]
  simp only [List.append_assoc]

end ConLecheX86.Hand.PinTie
