import ConLecheX86Text.Version14
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Closed.TmajAtC3M
import ConLecheX86.F2.Compose.Bridge.B16MakersM
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)

namespace ConLecheX86.F2.Compose.Closed.TmajAtC3MDis

open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.Closed.TmajAtC3M

variable [XHost]

theorem mkLListK_g4_textM : MkLListKG4TextM := by
  intro k hk hvar M L2 L T hV nd
  exact ConLecheX86.F2.Compose.Bridge.B16MakersM.mkLListK_g4_of_textM hk hvar M L T hV nd

/-- **`st_mk_llist`, knot form, every tier whose view is the map's whole view: CLOSED.** -/
theorem llistK_c3M {ro : Program} [HostOf ConLecheX86.Text.Version14.code ro] (M : LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (nm : Nat) :
    (ConLecheX86.F2.Prove.F11.G4.mkLListK T nm).Meets 0 (Kraken.Labels.label! "st_mk_llist") :=
  TmajAtC3M.llistK_c3M (ro := ro) mkLListK_g4_textM M L T hV nm

end ConLecheX86.F2.Compose.Closed.TmajAtC3MDis
