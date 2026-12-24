import ConLecheX86Text.Version30
import ConLecheX86.F2.Compose.Supply.GClosedKI
import ConLecheX86.F2.Compose.Supply.KnotC3Closed

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Compose.ValueM (mapAtOf)
open ConLecheX86.F2.Compose.Supply.RestIMc (Given)

namespace ConLecheX86.F2.Compose.Supply.GClosedKC

/-- **`g` with every input paid**: the bridges, the knot entries, `frm_at`, `hps_at`, `htl_at`, `ind_at` and the
knot `hc3`. -/
theorem g_closedKC [XHost]
    [HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
    (h64 : System.Platform.numBits = 64) :
    ∀ a : CallArgs, Given (mapAtOf a) a.b.size :=
  ConLecheX86.F2.Compose.Supply.GClosedKI.g_closedKI
    ConLecheX86.F2.Compose.Supply.KnotC3Closed.knotFns_c3 h64

end ConLecheX86.F2.Compose.Supply.GClosedKC
