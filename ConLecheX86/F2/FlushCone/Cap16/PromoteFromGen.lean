import ConLecheX86Text.Version14
import ConLecheX86.F2.FlushCone.Cap16.PromoteMemoMakers
import ConLecheX86.F2.FlushCone.Cap16.MakersDwlC16
import ConLecheX86.F2.FlushCone.Cap16.PromoteMeetsTstr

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

/-- **`cap_promote` behind its prologue, at the flush view with the memo beside it**: for the store the promotion reads,
the new generation and the walk area's base, from the makers' lifts. -/
theorem fromGen_pv [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (LF : ConLecheX86.F2.Prove.Cap16.Makers54C16.Lifts) (src : Store) (gen : BitVec 32) (wb : BitVec 64) :
    ConLecheX86.F2.Prove.Cap16.Top.FromGen (memT ConLecheX86.F2.Prove.Cap16.Part119.PV src gen wb) :=
  (ConLecheX86.F2.Prove.Cap16.Whole648C16.capPromote_whole_648_c16_tstr (memT ConLecheX86.F2.Prove.Cap16.Part119.PV src gen wb)
    (ro := ConLecheX86.Text.Version14.rodata)
    (fun hv => ConLecheX86.F2.Prove.Cap16.Makers54C16.payloadLaw_pv hv.1)
    ((ConLecheX86.F2.Prove.Cap16.Makers54C16.makers_pv_f2 (ro := ConLecheX86.Text.Version14.rodata) LF).mem src gen wb)
    (fun y => internBytes_mem
      (ConLecheX86.F2.Prove.Cap16.Makers54C16.hint_pv_f2 (ro := ConLecheX86.Text.Version14.rodata) LF y))
    (ConLecheX86.F2.Prove.Cap16.Top.Units.above_memT ConLecheX86.F2.Prove.Cap16.Top.Units.above_PV src gen wb)).2

end ConLecheX86.F2.Prove.Cap16.FlushAll
