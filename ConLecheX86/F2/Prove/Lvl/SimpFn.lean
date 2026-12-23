import ConLecheX86.F2.Prove.Lvl.SimpBin
import ConLecheX86.F2.Prove.Lvl.SimpImax
import ConLecheX86.F2.Prove.Lvl.SimpWrap
import ConLecheX86.F2.Prove.Lvl.SimpTop
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.Lvl.LvlC
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Lvl.LvlC (IsL lo32 hi32 dec32 cSlack LArg ocode isL_of_decodeL memo_put_self memo_put_ne)
open ConLecheX86.F2.Prove.Lvl.SimpM
open_if_ns ConLecheX86.F2.Prove.Lvl.LvlC
open ConLecheX86.F2.Prove.Lvl.SimpW

namespace ConLecheX86.F2.Prove.Lvl.Simp
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Lvl

variable [XHost]

theorem lvl_simplify_meets {V : Tables2} {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.lvl_simplify k)
    (hsucc : (ConLecheX86.F2.Prove.Store.mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (hmax : (ConLecheX86.F2.Prove.Store.mkLMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (himax : (ConLecheX86.F2.Prove.Store.mkLIMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_limax"))
    (hkeep : LKeep V) :
    (simpC V).Meets 0 (Kraken.Labels.label! "lvl_simplify") :=
  have hcomb : (combC V).Meets 0 (Kraken.Labels.label! "lvl_combining") :=
    Simp.lvl_combining_meets hk hsucc hmax
  have hk' : XInfixAt Simp.code k := Simp.code_eq_text2 ▸ hk
  SimpTop.lvl_simplify_meets hk hcomb hsucc himax hkeep
    (fun n hself x R ra t => SimpBin.r_bin hk' V n hself hcomb x R ra t)
    (fun n x R ra t σ₂ img₂ vi₂ => SimpBin.r_imax0 hk' V n hcomb x R ra t σ₂ img₂ vi₂)
    (fun n x R ra t σ₂ img₂ vi₂ => SimpImax.r_imax1 hk' V n hcomb x R ra t σ₂ img₂ vi₂)
    (fun n x R ra t σ₂ img₂ vi₂ => SimpImax.r_imax2 hk' V n himax x R ra t σ₂ img₂ vi₂)
    (fun n x R ra t σ₁ img₁ vi₁ => SimpWrap.r_wrapq hk' V n x R ra t σ₁ img₁ vi₁)
    (fun n x R ra t σw imgw viw => SimpWrap.r_wrap hk' V n hsucc x R ra t σw imgw viw)
    (fun n x R ra t σp imgp vip => SimpWrap.r_put hk' V n hkeep x R ra t σp imgp vip)

end ConLecheX86.F2.Prove.Lvl.Simp
