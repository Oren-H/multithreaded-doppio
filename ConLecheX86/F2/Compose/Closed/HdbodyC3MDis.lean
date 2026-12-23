import ConLecheX86Text.Version14
import ConLecheX86.F2.Compose.Closed.HdbodyC3M
import ConLecheX86.F2.Compose.Closed.env_find
import ConLecheX86.F2.Compose.Closed.StepSpine
import ConLecheX86.F2.Compose.Placed3.Part1

open Kraken.X64

open X86WP X86WP.Mech X86WP.Heap SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Closed.HdbodyC3MDis

/-- **The map's knot view holds `Nat`'s name in slot 3**, with no hypothesis. -/
theorem natNameSlot_KV [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ConLecheX86.F2.Prove.F7.DefeqC.NatNameSlot (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) :=
  fun _fe _st _hs (h : ConLecheX86.Prove.View.HOKW _fe _st _hs) => ⟨h.bi.1, (h.wk .natName).2⟩

end ConLecheX86.F2.Compose.Closed.HdbodyC3MDis
