import ConLecheX86.F2.FlushCone.Cap16.PromoteMemoMakers
import ConLecheX86.F2.FlushCone.Cap16.MakersDwlC16
import ConLecheX86.F2.FlushCone.Cap16.PromoteMeets648
import ConLecheX86.Check.Final
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoBignat
import ConLecheX86.F2.FlushCone.Cap16.PromoteLListLoop
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoTstrArm2

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model (Store)
open ConLecheX86.Prove.Store (Tables2)

namespace ConLecheX86.F2.Prove.Cap16.FlushAll

/-- `st_intern_str`'s contract over any bytes, with the memo's area beside the tables. -/
theorem internBytes_mem [XHost] {V : Tables2} {src : Store} {gen : BitVec 32} {wb : BitVec 64} {y : ByteArray}
    (h : (ConLecheX86.F2.Prove.Store.internBytesVC V y).Meets 0 (Kraken.Labels.label! "st_intern_str")) :
    (ConLecheX86.F2.Prove.Store.internBytesVC (memT V src gen wb) y).Meets 0
      (Kraken.Labels.label! "st_intern_str") :=
  mkVC_mem (fun _ _ _ _ hm => ⟨ConLecheX86.Model.bytesNode y, hm⟩) h

end ConLecheX86.F2.Prove.Cap16.FlushAll
