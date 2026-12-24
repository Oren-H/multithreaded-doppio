import ConLecheX86Text.Version30
import ConLecheX86.F2.Compose.Supply.DefeqArmsM
import ConLecheX86.F2.Prove.F7.DefeqStated
import ConLecheX86.F2.Compose.Bridge.KnotArmsM
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Prove.F7.ProofIrrel
import ConLecheX86.F2.Prove.F7.G7aSpec

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLeche

namespace ConLecheX86.F2.Compose

open ConLecheX86.F2.Prove.F7 (KnotBelow armC)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.View (WholeLaws)

variable [XHost] (K : EnvV → Nat → Bool → KnotH) (UW : ConLecheX86.F2.Prove.F7.Loop.UnfoldM)

/-- **`defeq_lazy` at `KV M L`, at one rank.** -/
theorem defeqLazy_ofM {L2 : Lim2} (M : LMap) (L : WholeLaws L2) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version30.fn.defeq k) {k2 : Nat} (hk2 : XInfixAt ConLecheX86.Text.Version30.fn.defeq_two_types k2) (f : Nat) (hf1 : 1 ≤ f)
    (hKC : ConLecheX86.F2.Prove.F7.DefeqLazy.WcSlot K)
    (hb : KnotBelow (Bridge.KnotArmsM.KV M L) K (f + 1))
    (oA : DefeqArmsAt K UW M L f)
    {nd : Nat} (hpw : (ConLecheX86.F2.Prove.F7.propPwC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0
      (Kraken.Labels.label! "prop_pw"))
    (hnd : nd + 48 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hpiA : (armC (Bridge.KnotArmsM.KV M L) K
      ConLecheX86.F2.Prove.F7.ProofIrrel.proofIrrelA f).Meets 0 (Kraken.Labels.label! "proof_irrel")) :
    (ConLecheX86.F2.Prove.F7.V13.armNeC (Bridge.KnotArmsM.KV M L) K
      (ConLecheX86.F2.Prove.F7.DefeqStated.lazyU UW) f).Meets 0
      (Kraken.Labels.label! "defeq_lazy") := by
  obtain ⟨hq, hld, hpp, hst, hqne, hsi, hrefl⟩ := oA
  exact ConLecheX86.F2.Prove.F7.DefeqStated.defeq_lazy_meets
    (Bridge.KnotArmsM.KV M L) K UW hk hk2 f hf1 (hb f (Nat.lt_succ_self f))
    (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) rfl hKC
    hqne hq hpw hnd hpiA hld hpp hst hrefl hsi

end ConLecheX86.F2.Compose
