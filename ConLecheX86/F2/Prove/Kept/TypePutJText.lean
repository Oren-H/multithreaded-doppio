import ConLecheX86.F2.Prove.Kept.TypePutJ
import ConLecheX86.F2.Prove.Kept.TypePutJProbeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Kept.Fresh (freshStore)
open ConLecheX86.F2.Prove.Kept.Fresh (FArgs freshC fCells FreshWords NameOK)
open ConLecheX86.F2.Prove.Kept.TypePut
open ConLecheX86.F2.Prove.Kept.WcorePut (tag_ult and_nres_low freshW_small bound5 post_lift)
open ConLecheX86.F2.Prove.Kept.PutRoom (area_join region72 frame72)
open ConLecheX86.Prove.Exit (GiveUpAt kept_trans)

namespace ConLecheX86.F2.Prove.Kept.TypePutJ

open_if_ns ConLecheX86.Prove.Kept.TypePutJ ConLecheX86.Prove.Kept ConLecheX86.Prove
variable [XHost]

theorem kr_type_put_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.kr_type_put k)
    (hfar : farT1C.Meets 56 (Kraken.Labels.label! "kr_far_t1m"))
    (hf : freshC.Meets 16 (Kraken.Labels.label! "kr_fresh"))
    (hx : XPut.xPutC.Meets 72 (Kraken.Labels.label! "kr_x_put"))
    (hl : LmPut.lmPutC.Meets 48 (Kraken.Labels.label! "lm_put")) :
    typePutCJ.Meets 72 (Kraken.Labels.label! "kr_type_put") :=
  typePut_meets_code (code_eq_text ▸ hk) hfar hf hx (X86WP.Mech.Contract.Meets.mono_room hl (by decide) (by decide))

end ConLecheX86.F2.Prove.Kept.TypePutJ

namespace ConLecheX86.F2.Prove.Kept.TypePutJ

open ConLecheX86.Prove.Kept
variable [XHost]

theorem kr_type_put_meets_j {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.kr_type_put k)
    (hfar : farT1C.Meets 56 (Kraken.Labels.label! "kr_far_t1m"))
    (hf : freshC.Meets 16 (Kraken.Labels.label! "kr_fresh"))
    (hx : XPut.xPutC.Meets 72 (Kraken.Labels.label! "kr_x_put"))
    (hl : LmPut.lmPutC.Meets 48 (Kraken.Labels.label! "lm_put")) :
    typePutCJ.Meets 72 (Kraken.Labels.label! "kr_type_put") :=
  kr_type_put_meets_f2 hk hfar hf hx hl

end ConLecheX86.F2.Prove.Kept.TypePutJ
