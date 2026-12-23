import ConLecheX86.Compose.Supply.VinShape
import ConLecheX86.Prove.F11.Drv.TailFA
import ConLecheX86.Prove.F11.StreamKCheckC

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.Compose.Supply.TailSupply

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Drv (ShapeRd)

variable [XHost]

theorem hV_shapeV :
    ∀ (R : ConLecheX86.Prove.F11.RO) (b : ConLecheX86.Prove.F11.Blk) (a : BitVec 64) (p : BlockShape),
      ShapeRd R b a p →
      ConLecheX86.Prove.F11.shapeV.ok p a ∧
        (ConLecheX86.Prove.F11.ROAcc R →
          ConLecheX86.Prove.F11.StreamKCheck.VIn ConLecheX86.Prove.F11.shapeV R p a ∧
            ConLecheX86.Prove.F11.shapeV.acc p a) :=
  fun _ _ _ _ h =>
    ⟨trivial, fun hacc => ⟨ConLecheX86.Compose.Supply.VinShape.vIn_shapeV_of_shapeRd hacc h, trivial⟩⟩

end ConLecheX86.Compose.Supply.TailSupply
