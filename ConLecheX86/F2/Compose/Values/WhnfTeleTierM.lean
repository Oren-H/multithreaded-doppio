import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86Text.Version26
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Bridge.KnotArmsM
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Closed.ib_alloc
import ConLecheX86.F2.Prove.F11.Leaf.WhnfTele
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.F11.Leaf.WhnfTeleText

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Values.WhnfTeleTierM

/-- **The same, with the `whnf` premise at the producer's spelling** `whnfC (KnotArmsM.KV M V.WL) V.Knot`: that
it typechecks against the tier's fields is the check that the two spellings are the same term. -/
theorem whnfTele_tierM_atKV (code ro : Program) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (V : ConLecheX86.F2.Compose.Views) :
    ∀ [XHost] [ConLecheX86.Compose.HostOf code ro]
      (_P_ib_alloc : ConLecheX86.Text.F2.fn.ib_alloc <:+: code)
      {k : Nat}, XInfixAt ConLecheX86.Text.Version26.fn.ib_whnf_tele k →
      ∀ c nd : Nat, 48 + c ≤ nd →
      (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL)
        V.Knot ConLecheX86.Model.knotFuel).Meets 0 (Kraken.Labels.label! "whnf") →
      (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) c).Meets 0
        (Kraken.Labels.label! "st_mk_fvar") →
      (ConLecheX86.F2.Prove.F11.Leaf.inst1IK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) c).Meets 0
        (Kraken.Labels.label! "inst1_m") →
      (ConLecheX86.F2.Prove.F11.Leaf.whnfTeleK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "ib_whnf_tele") := by
  intro _ _ hP _ hk c nd hnd hwh hfv hi1
  obtain ⟨_, h_al⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) hP
  exact ConLecheX86.F2.Prove.F11.Leaf.WhnfTele.ib_whnf_tele_meets
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hk c nd hnd
    (ConLecheX86.F2.Compose.Closed.ib_alloc_closed h_al) hwh hfv hi1

end ConLecheX86.F2.Compose.Values.WhnfTeleTierM
