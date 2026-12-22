import ConLecheX86Text.Version9
import ConLecheX86.F2.Compose.Supply.DefeqArmsM
import ConLecheX86.F2.Prove.F7.DefeqStated
import ConLecheX86.F2.Compose.Bridge.KnotArmsM
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Prove.F7.ProofIrrel
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.KnotWc

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLeche

namespace ConLecheX86.F2.Compose

open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Prove.F7 (KnotBelow armC theKnot)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.View (WholeLaws)

variable [XHost]

/-- **`defeq_lazy` at `KV M L`, at one rank**. `DefeqArmsOutM M L f` supplies `quick_defeq`, `lazy_delta`,
`defeq_proj_pair` and `defeq_stuck`; `hpw`, `hnd`, `hpiA` and `hsl` are the caller's; the knot comes from `hb` one
level below; its `whnfCore` slot is `KnotWc.m3_wc_slot`, the view `KView.withEnv (wholeKView M L)` by
definition. -/
theorem defeqLazy_ofM {L2 : Lim2} (M : LMap) (L : WholeLaws L2) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version9.fn.defeq k) (f : Nat)
    (hb : KnotBelow (Bridge.KnotArmsM.KV M L) (theKnot L2 (m3BodiesU5F2 L2)) (f + 1))
    (oA : DefeqArmsOutM M L f)
    {nd : Nat} (hpw : (ConLecheX86.F2.Prove.F7.propPwC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0
      (Kraken.Labels.label! "prop_pw"))
    (hnd : nd + 48 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hpiA : (armC (Bridge.KnotArmsM.KV M L) (theKnot L2 (m3BodiesU5F2 L2))
      ConLecheX86.F2.Prove.F7.ProofIrrel.proofIrrelA f).Meets 0 (Kraken.Labels.label! "proof_irrel"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len")) :
    (armC (Bridge.KnotArmsM.KV M L) (theKnot L2 (m3BodiesU5F2 L2))
      (fun e k fe => M3c.defeqLazyGHF2 e k fe (M3c.propIrrelSHF2 k fe) (M3c.lazyDeltaStepFHF2 e k fe)) f).Meets 0
      (Kraken.Labels.label! "defeq_lazy") := by
  obtain ⟨hq, hld, hpp, hst⟩ := oA
  exact ConLecheX86.F2.Prove.F7.DefeqStated.defeq_lazy_meets
    (Bridge.KnotArmsM.KV M L) (theKnot L2 (m3BodiesU5F2 L2)) hk f (hb f (Nat.lt_succ_self f))
    (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) rfl L2 (ConLecheX86.F2.Prove.F7.KnotWc.m3_wc_slot L2)
    hq hpw hnd hpiA hld hpp hst hsl


end ConLecheX86.F2.Compose
