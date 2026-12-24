import ConLecheX86Text.Version30
import ConLecheX86.F2.Compose.Closed.IpwM
import ConLecheX86.F2.Compose.Closed.Part292d
import ConLecheX86.F2.Compose.Bridge.Inst1MKnotM
import ConLecheX86.F2.Compose.Supply.ZeroWordsText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed.IpwMDis

variable [XHost]
  [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]

theorem ib_inst_pis_with_c3M_closed (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (hM : M.Is Lb)
    {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (nd : Nat) (h32 : 32 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.InstPis.ipwC T nd).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with") :=
  ConLecheX86.F2.Compose.Closed.IpwM.ib_inst_pis_with_c3M M hM L T hV nd h32
    (fun i0 st0 => ConLecheX86.F2.Compose.Closed.Part292d.inst1_m_closed_wk i0 st0)
    (@fun _ _ hM' _ L' hD _ _ _ hnd hdm hn =>
      ConLecheX86.F2.Compose.Bridge.L18M.inst1K_of_native_plainM hM' L' hD hnd hdm hn)

end ConLecheX86.F2.Compose.Closed.IpwMDis
