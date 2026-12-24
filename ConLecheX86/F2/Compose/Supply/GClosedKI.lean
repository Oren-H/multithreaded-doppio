import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Supply.GClosedKT
import ConLecheX86.F2.Compose.Supply.IndAtK

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Compose.ValueM (mapAtOf)
open ConLecheX86.F2.Compose.Supply.RestIMc (Given)

namespace ConLecheX86.F2.Compose.Supply.GClosedKI

/-- **`g` with the bridges, the knot entries, `frm_at`, `hps_at`, `htl_at` and `ind_at` paid.** -/
theorem g_closedKI [XHost]
    [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (hc3 : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL)
    (h64 : System.Platform.numBits = 64) :
    ∀ a : CallArgs, Given (mapAtOf a) a.b.size :=
  ConLecheX86.F2.Compose.Supply.GClosedKT.g_closedKT hc3
    ConLecheX86.F2.Compose.Supply.IndAtK.ind_atK h64

end ConLecheX86.F2.Compose.Supply.GClosedKI
