import ConLecheX86Text.Version14
import ConLecheX86.F2.Compose.Supply.GClosedKF
import ConLecheX86.F2.Compose.Supply.HpsAtG

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Compose.ValueM (MapAt mapAtOf viewsAt)
open ConLecheX86.F2.Compose.Supply.ArmsAtMap (armsAt)
open ConLecheX86.F2.Compose.Supply.RestIMc (Given)
open ConLecheX86.F2.Compose.Supply.GivenIMc (FRmAt HPsAt HTlAt)

namespace ConLecheX86.F2.Compose.Supply.GClosedKH

/-- **`g` with the bridges, the knot entries, `frm_at` and `hps_at` paid.** -/
theorem g_closedKH [XHost]
    [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (hc3 : ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL)
    (ind_at : ∀ [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata] (P : MapAt) (n : Nat),
      FRmAt P n → HPsAt P n → HTlAt P n →
      (ConLecheX86.Prove.F9.Decl.kindC (armsAt P n).toIface (some 6)).Meets 0
        (Kraken.Labels.label! "ib_check_ind_decl"))
    (htl_at : ∀ (P : MapAt) (n : Nat), HTlAt P n)
    (h64 : System.Platform.numBits = 64) :
    ∀ a : CallArgs, Given (mapAtOf a) a.b.size :=
  ConLecheX86.F2.Compose.Supply.GClosedKF.g_closedKF hc3 ind_at
    (ConLecheX86.F2.Compose.Supply.HpsAtG.hps_at_g hc3) htl_at h64

end ConLecheX86.F2.Compose.Supply.GClosedKH
