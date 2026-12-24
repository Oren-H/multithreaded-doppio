import ConLecheX86.F2.Prove.Kept.CtValPut
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Kept.Fresh (FArgs freshC fCells FreshWords NameOK)
open ConLecheX86.Prove.Kept.Fresh (freshStore)
open ConLecheX86.Prove.Kept.CtPut (frame48 low32 sat_open2 wpS_open2)
open ConLecheX86.Prove.Exit (GiveUpAt)

namespace ConLecheX86.F2.Prove.Kept.CtPut

/-- The blocks above are the reader's reading of the pinned text. -/
theorem valCode_eq_text : valCode = ConLecheX86.Text.F2.fn.kr_ctval_put := by rfl

variable [XHost]

theorem kr_ctval_put_meets_f2_of {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.kr_ctval_put k)
    (hf : freshC.Meets 16 (Kraken.Labels.label! "kr_fresh")) :
    (ctPutC 4).Meets 48 (Kraken.Labels.label! "kr_ctval_put") :=
  valPut_meets_code (valCode_eq_text ▸ hk) hf

end ConLecheX86.F2.Prove.Kept.CtPut
