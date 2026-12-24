import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Prove.F9.AllLpXM
import ConLecheX86.F2.Compose.Bridge.WalkFitM
import ConLecheX86.F2.Prove.Walk.Wrap

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Compose.Closed.OfM

variable [XHost]

theorem all_lparams_defined_closedM {code ro : Program}
    [ConLecheX86.Compose.HostOf code ro]
    (P_walk_wrap : ConLecheX86.Text.F2.fn.walk_wrap <:+: code)
    (P_lpu : ConLecheX86.Text.Version26.fn.lpu <:+: code)
    (P_lpu2 : ConLecheX86.Text.Version26.fn.lpu2 <:+: code)
    (T : ConLecheX86.F2.Prove.F11.TierI) (M : LMap) (nd : Nat) (hnd : 96 ≤ nd)
    {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version26.fn.all_lparams_defined k)
    (hfirst : ConLecheX86.Hand.Prove.Lpu2.Top.firstC.Meets 0 (Kraken.Labels.label! "names_first")) :
    (ConLecheX86.F2.Prove.F9.Resolve.allLPDN T nd).Meets 0
      (Kraken.Labels.label! "all_lparams_defined") := by
  obtain ⟨_, h_walk_wrap⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_walk_wrap
  obtain ⟨_, h_lpu⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_lpu
  obtain ⟨_, h_lpu2⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_lpu2
  exact ConLecheX86.F2.Prove.F9.Resolve.all_lparams_defined_meets_ofXM T M (by omega) L hV
    (ConLecheX86.F2.Compose.Bridge.WalkFitM.hwfit_wholeM M L) hk h_lpu h_lpu2 hfirst
    (ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_f2 h_walk_wrap)

end ConLecheX86.F2.Compose.Closed.OfM
