import ConLecheX86.F2.Prove.Kept.TypeGet
import ConLecheX86Text.Version37

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open ConLecheX86.F2.Prove.Kept (SX smallU)

namespace ConLecheX86.F2.Prove.Kept.TypeGet

theorem code_eq_text : code = ConLecheX86.Text.Version37.fn.kr_type_get := by rfl

variable [XHost]

theorem kr_type_get_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.kr_type_get k)
    (hx : XGet.xGetC.Meets 72 (Kraken.Labels.label! "kr_x_get"))
    (hl : ConLecheX86.Prove.Kept.LmGet.lmGetC.Meets 0 (Kraken.Labels.label! "lm_get"))
    (hfar : (KrFarX.farC 1536#64 1544#64).Meets 56 (Kraken.Labels.label! "kr_far_t1m")) :
    typeGetC.Meets 72 (Kraken.Labels.label! "kr_type_get") :=
  typeGet_meets_code (code_eq_text ▸ hk) hx (hl.mono_room (by decide) (by decide)) hfar

end ConLecheX86.F2.Prove.Kept.TypeGet
