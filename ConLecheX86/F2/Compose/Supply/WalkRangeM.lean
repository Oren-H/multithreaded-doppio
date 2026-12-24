import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Supply.StepWalk
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Compose.Bridge.FreshT
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Compose.Bridge.RangeKnotWM
import ConLecheX86.F2.Compose.Supply.PartWalkText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)

namespace ConLecheX86.F2.Compose.Supply.WalkRangeM

variable [XHost]

theorem instRevRange_field_noSlackM [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] (M : LMap) (V : ConLecheX86.F2.Compose.Views)
    {ka kl kp kb ke kj kw : Nat}
    (hka : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app ka)
    (hkl : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam kl)
    (hkp : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi kp)
    (hkb : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar kb)
    (hke : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let ke)
    (hkj : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj kj)
    (hkw : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kw)
    {k : Nat} (nd : Nat) (hk : XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k) (hnd : 32 ≤ nd) :
    (ConLecheX86.F2.Prove.F7.instRevRangeK
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nd).Meets 0
      (Kraken.Labels.label! "inst_rev_range_m") :=
  ConLecheX86.F2.Compose.Bridge.RangeKnotWM.instRevRangeK_of_rangeCM M V.WL
    (fun st0 i0 g dd => ConLecheX86.F2.Compose.Supply.StepWalk.rangeM_wk hk hka hkl hkp hkb hke hkj hkw i0 st0 g dd)
    nd hnd ConLecheX86.F2.Compose.Supply.StepWalk.dm16_slack

/-- `instRevRange_field_noSlackM` with the unused bound `nd + 512 ≤ cStackSlack` kept. -/
theorem instRevRange_fieldM [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] (M : LMap) (V : ConLecheX86.F2.Compose.Views)
    {ka kl kp kb ke kj kw : Nat}
    (hka : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app ka)
    (hkl : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam kl)
    (hkp : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi kp)
    (hkb : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar kb)
    (hke : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let ke)
    (hkj : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj kj)
    (hkw : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kw)
    {k : Nat} (nd : Nat) (hk : XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k) (hnd : 32 ≤ nd)
    (_hnd' : nd + 512 ≤ ConLecheX86.Prove.F7.cStackSlack) :
    (ConLecheX86.F2.Prove.F7.instRevRangeK
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nd).Meets 0
      (Kraken.Labels.label! "inst_rev_range_m") :=
  instRevRange_field_noSlackM M V hka hkl hkp hkb hke hkj hkw nd hk hnd

theorem instRevRangeC_fieldM [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] (M : LMap) (V : ConLecheX86.F2.Compose.Views)
    {ka kl kp kb ke kj kw : Nat}
    (hka : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app ka)
    (hkl : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam kl)
    (hkp : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi kp)
    (hkb : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar kb)
    (hke : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let ke)
    (hkj : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj kj)
    (hkw : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kw)
    {k : Nat} (nd : Nat) (hk : XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k) (hnd : 32 ≤ nd) :
    (ConLecheX86.F2.Prove.F7.instRevRangeCK
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nd).Meets 0
      (Kraken.Labels.label! "inst_rev_range_c") :=
  ConLecheX86.F2.Compose.Bridge.RangeKnotWM.instRevRangeCK_of_rangeShCM M V.WL
    (fun st0 i0 g dd => ConLecheX86.F2.Compose.Supply.StepWalk.rangeShM_wk hk hka hkl hkp hkb hke hkj hkw i0 st0 g dd)
    nd (Nat.le_trans (by decide) hnd) ConLecheX86.F2.Compose.Supply.StepWalk.dm16_slack

end ConLecheX86.F2.Compose.Supply.WalkRangeM
