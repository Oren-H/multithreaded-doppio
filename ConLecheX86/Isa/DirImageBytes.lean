import ConLecheX86.Isa.LinkV2
import ConLecheX86.Isa.DirImageLit169

open Kraken.X64

namespace ConLecheX86.Engine.RoImage

open ConLecheX86.Check

theorem dirImage_word_length [Kraken.Labels] (n : Nat) (e) (a : Int64) :
    (dirImage (.word n e) a).length = n := by
  simp only [dirImage, List.length_map, Int.toBytes_length]

theorem dirImage_byteArray_length [Kraken.Labels] (arr : ByteArray) (a : Int64) :
    (dirImage (.byteArray arr) a).length = arr.data.size := by
  simp only [dirImage, List.length_map, Array.length_toList]

theorem dirImage_instr [Kraken.Labels] (i) (a : Int64) :
    dirImage (.instr i) a = [] := rfl

theorem dirImage_label [Kraken.Labels] (l : Kraken.Label) (a : Int64) :
    dirImage (.label l) a = [] := rfl

end ConLecheX86.Engine.RoImage
