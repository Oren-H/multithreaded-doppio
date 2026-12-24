import ConLecheX86.F2.Prove.Kept.WcoreGet
import ConLecheX86Text.Version37

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open ConLecheX86.F2.Prove.Kept (SX smallU)
open ConLecheX86.F2.Prove.Kept.FarT2 (At left farT2C)

namespace ConLecheX86.F2.Prove.Kept.WcoreGet

theorem code_eq_text : code = ConLecheX86.Text.Version37.fn.kr_wcore_get := by rfl

variable [XHost]

theorem kr_wcore_get_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.kr_wcore_get k)
    (hx : XGet.xGetC.Meets 72 (Kraken.Labels.label! "kr_x_get"))
    (hl : ConLecheX86.Prove.Kept.LmGet.lmGetC.Meets 0 (Kraken.Labels.label! "lm_get"))
    (hf : farT2C.Meets 56 (Kraken.Labels.label! "kr_far_t2m")) :
    wcoreGetC.Meets 88 (Kraken.Labels.label! "kr_wcore_get") :=
  wcoreGet_meets_code (code_eq_text ▸ hk) hx hl hf

end ConLecheX86.F2.Prove.Kept.WcoreGet
