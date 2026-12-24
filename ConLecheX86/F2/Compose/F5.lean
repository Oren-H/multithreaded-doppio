import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.FieldsF5
import ConLecheX86.F2.Compose.FieldsF8
import ConLecheX86.F2.Prove.F5.Wscoped2
import ConLecheX86.F2.Prove.F5.SpineText2
import ConLecheX86.F2.Prove.F5.HasLooseBVar2
import ConLecheX86.F2.Prove.F5.MkAppN2
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.F5c.CalleesC
import ConLecheX86.F2.Prove.F5c.CtAtC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.GenMkFull2
import ConLecheX86.F2.Prove.Store.MkLListFull2
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Compose.Bridge.B11Makers
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F5.MkAppN2Text
import ConLecheX86.F2.Prove.F5.HasLooseBVar2Text
import ConLecheX86.F2.Prove.Store.MkLamText
import ConLecheX86.F2.Prove.Store.MkApp2Text

open Kraken.X64

namespace ConLecheX86.F2.Compose.F5

open Kraken.X64.Parser X86WP X86WP.Mech
open ConLecheX86.Prove.Store (Tables2 TablesKeep2)

variable [XHost]

/-! ## The edges -/

/-! ## The leaves: each function's own theorem -/

theorem mk_app_n_filler [ConLecheX86.F2.Prove.Store.MkApp.FarOK] {T : Tables2} (hV : TablesKeep2 T) {dg k k_app : Nat}
    (hdg : dg + 32 < 2 ^ 64)
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.mk_app_n k)
    (h_app : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app k_app) :
    (ConLecheX86.F2.Prove.F5.MkAppN.mkAppNC T).Meets (dg + 32) (Kraken.Labels.label! "mk_app_n") :=
  ConLecheX86.F2.Prove.F5.MkAppN.mk_app_n_meets hk T hV hdg
    ((ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 h_app).mono_room (Nat.zero_le dg) (by omega))

end ConLecheX86.F2.Compose.F5
