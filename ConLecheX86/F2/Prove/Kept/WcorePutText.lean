import ConLecheX86.F2.Prove.Kept.WcorePut
import ConLecheX86.F2.Prove.Kept.WcorePutProbeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Kept.Fresh (freshStore)
open ConLecheX86.F2.Prove.Kept.Fresh (FArgs freshC fCells FreshWords NameOK)
open ConLecheX86.F2.Prove.Kept.TypePut (FreshOK)
open ConLecheX86.Prove.Exit (GiveUpAt kept_trans)

namespace ConLecheX86.F2.Prove.Kept.WcorePut

open_if_ns ConLecheX86.Prove.Kept.WcorePut ConLecheX86.Prove.Kept ConLecheX86.Prove
variable [XHost]

theorem kr_wcore_put_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.kr_wcore_put k)
    (hf : freshC.Meets 16 (Kraken.Labels.label! "kr_fresh"))
    (hx : XPut.xPutC.Meets 72 (Kraken.Labels.label! "kr_x_put"))
    (hl : LmPut.lmPutC.Meets 48 (Kraken.Labels.label! "lm_put"))
    (hfar : FarT2.farT2C.Meets 56 (Kraken.Labels.label! "kr_far_t2m")) :
    wcorePutC.Meets 72 (Kraken.Labels.label! "kr_wcore_put") :=
  wcorePut_meets_code (code_eq_text ▸ hk) hf hx hl hfar

end ConLecheX86.F2.Prove.Kept.WcorePut
