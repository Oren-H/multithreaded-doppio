import Kraken.ToBytes
import ConLecheX86.Compose.QuadBytes
import ConLecheX86.Prove.F1.Line
import ConLecheX86.Hand.PinTie.Defs
import ConLecheX86.Hand.PinTie.DataDumps

open Kraken.X64

namespace ConLecheX86.Hand.PinTie

/-- The little-endian bytes of the 64-bit words `c`. -/
def chunkBytes (c : List Int64) : List UInt8 := c.flatMap (fun w => Int.toBytes 8 w.toInt)

/-- The words of a list of chunks, as bytes, are the bytes of each chunk, flattened. -/
theorem flatten_flatMap_toBytes (L : List (List Int64)) :
    L.flatten.flatMap (fun w => Int.toBytes 8 w.toInt) = (L.map chunkBytes).flatten := by
  induction L with
  | nil => rfl
  | cons c L ih => simp [List.flatten_cons, List.flatMap_append, ih, chunkBytes]

/-- The image's bytes of `.quad` words, as `UInt8`, are `Int.toBytes 8` of the words. -/
theorem bytesU_flatMap_quadBytes (L : List Int64) :
    ConLecheX86.Prove.F1.bytesU (L.flatMap ConLecheX86.Compose.Value.quadBytes) =
      L.flatMap (fun w => Int.toBytes 8 w.toInt) := by
  induction L with
  | nil => rfl
  | cons w L ih =>
    simp only [List.flatMap_cons, ConLecheX86.Prove.F1.bytesU, List.map_append] at ih ⊢
    rw [ih]
    congr 1

end ConLecheX86.Hand.PinTie
