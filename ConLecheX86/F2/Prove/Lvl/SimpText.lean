import ConLecheX86.F2.Prove.Lvl.Simp
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Lvl.LvlC (IsL lo32 hi32 dec32 cSlack LArg ocode isL_of_decodeL memo_put_self memo_put_ne)
open_if_ns ConLecheX86.F2.Prove.Lvl.LvlC

namespace ConLecheX86.F2.Prove.Lvl.Simp

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Lvl

theorem code_eq_text2 : code = ConLecheX86.Text.F2.fn.lvl_simplify := by rfl

open ConLecheX86.F2.Prove.Lvl.SimpM
variable [XHost]

theorem lvl_combining_meets {V : Tables2} {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.lvl_simplify k)
    (hsucc : (ConLecheX86.F2.Prove.Store.mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (hmax : (ConLecheX86.F2.Prove.Store.mkLMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_lmax")) :
    (combC V).Meets 0 (Kraken.Labels.label! "lvl_combining") :=
  combC_meets_code (code_eq_text2 ▸ hk) V hsucc hmax

end ConLecheX86.F2.Prove.Lvl.Simp
