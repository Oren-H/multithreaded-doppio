import ConLecheX86Text.Version26
import ConLecheX86.F2.Compose.Supply.GClosedKH
import ConLecheX86.F2.Compose.Supply.HtlAtKClosed

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Compose.ValueM (MapAt mapAtOf viewsAt)
open ConLecheX86.F2.Compose.Supply.ArmsAtMap (armsAt)
open ConLecheX86.F2.Compose.Supply.RestIMc (Given)
open ConLecheX86.F2.Compose.Supply.GivenIMc (FRmAt HPsAt HTlAt)

namespace ConLecheX86.F2.Compose.Supply.GClosedKT

/-- **`g` with the bridges, the knot entries, `frm_at`, `hps_at` and `htl_at` paid.** -/
theorem g_closedKT [XHost]
    [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    (hc3 : ∀ [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL)
    (ind_at : ∀ [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata] (P : MapAt) (n : Nat),
      FRmAt P n → HPsAt P n → HTlAt P n →
      (ConLecheX86.Prove.F9.Decl.kindC (armsAt P n).toIface (some 6)).Meets 0
        (Kraken.Labels.label! "ib_check_ind_decl"))
    (h64 : System.Platform.numBits = 64) :
    ∀ a : CallArgs, Given (mapAtOf a) a.b.size :=
  ConLecheX86.F2.Compose.Supply.GClosedKH.g_closedKH hc3 ind_at
    (ConLecheX86.F2.Compose.Supply.HtlAtKClosed.htl_at_closed hc3) h64

end ConLecheX86.F2.Compose.Supply.GClosedKT
