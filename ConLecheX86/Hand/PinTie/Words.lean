import ConLecheX86.Hand.PinTie.GridOka
import ConLecheX86.Hand.PinTie.GridOkb
import ConLecheX86.Hand.PinTie.GridOkc
import ConLecheX86.Hand.PinTie.GridOkd

open Kraken.X64

namespace ConLecheX86.Hand.PinTie

/-! The chunks of the pin words are, as bytes, the chunks of the pin grid. -/

#pin_grid_all pinWords_chunks_grid

/-- The pin words, as little-endian bytes, are the five dumps each after its length, then 2 zero bytes. -/
theorem pinWords_toBytes : pinWords.flatMap (fun w => Int.toBytes 8 w.toInt) = buf5P := by
  rw [← pinGrid_eq]
  show pinWords.chunks.flatten.flatMap _ = pinGrid.chunks.flatten
  rw [flatten_flatMap_toBytes, pinWords_chunks_grid]

/-- **The pin words, as the read-only image holds their bytes, are the five dumps, each after its 8-byte
length**: the first 4,413,142 bytes of the `.quad` words `pinWords`. -/
theorem pinWords_buf5 :
    ConLecheX86.Prove.F1.bytesU ((pinWords.flatMap ConLecheX86.Compose.Value.quadBytes).take 4413142) =
      buf5 dump0 dump1 dump2 dump3 dump4 := by
  rw [ConLecheX86.Prove.F1.bytesU, List.map_take, ← ConLecheX86.Prove.F1.bytesU, bytesU_flatMap_quadBytes,
    pinWords_toBytes, buf5P_take]

end ConLecheX86.Hand.PinTie
