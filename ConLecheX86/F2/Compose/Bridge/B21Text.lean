import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Bridge.B21
import ConLecheX86.F2.Prove.Store.MkBVar2Text

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Compose.Bridge.B21

open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge
variable [XHost]

theorem st_mk_bvar_meetsK {T : ConLecheX86.F2.Prove.F11.TierI} (L : BvarLaws T.V) {nd k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar k) :
    (ConLecheX86.F2.Prove.F11.mkBVarK T nd).Meets 0 (Kraken.Labels.label! "st_mk_bvar") :=
  mkBVarK_of_mkBVarC L (ConLecheX86.F2.Prove.Store.MkBVar.st_mk_bvar_meets_f2 hk)

end ConLecheX86.F2.Compose.Bridge.B21
