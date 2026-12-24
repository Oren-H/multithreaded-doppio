import ConLecheX86.F2.Prove.F5.MkAppN2
import ConLecheX86Text.Version37

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.F2.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F7 (LiveE)
open ConLecheX86.F2.Prove.F7 (StoreStep2 cacheWords2)

namespace ConLecheX86.F2.Prove.F5.MkAppN

theorem code_eq_text : code = ConLecheX86.Text.Version37.fn.mk_app_n := by rfl

variable [XHost]

theorem mk_app_n_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.mk_app_n k) (V : Tables2)
    (hV : TablesKeep2 V) {dg : Nat} (hdg : dg + 32 < 2 ^ 64)
    (hmk : MkApp.mkAppC2.Meets dg (Kraken.Labels.label! "st_mk_app")) :
    (mkAppNC V).Meets (dg + 32) (Kraken.Labels.label! "mk_app_n") :=
  mkAppN_meets_code (code_eq_text ▸ hk) V hV hdg hmk

end ConLecheX86.F2.Prove.F5.MkAppN
