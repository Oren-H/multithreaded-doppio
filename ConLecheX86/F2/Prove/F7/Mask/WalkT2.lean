import ConLecheX86.F2.Prove.F7.KeyNoVar
import ConLecheX86.F2.Prove.F7.Mask.WalkProj
import ConLecheX86.Hand.Prove.F7.CvHit

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP (XHost)

namespace ConLecheX86.F2.Prove.F7.Mask.Pj

/-- A projection's node is not small: its word stands in the node. -/
theorem smallAt_proj {st : Store} {u sn i e : Nat} (hv : st.viewE? u = some (.proj sn i e)) : st.smallAt u = false := by
  unfold Store.smallAt
  rw [ConLecheX86.Link.node?_of_viewE hv]
  rfl

theorem t2Law_wholeM [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    T2Law (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) := by
  intro fe img kp σ hk u sn i e hv
  refine ⟨?_, fun r hr => hk.2.live.1 false .whnfCore u r hr⟩
  have h := hk.1.krel.t12.t2 u ⟨_, ConLecheX86.Link.node?_of_viewE hv⟩ (smallAt_proj hv)
  rw [h, ConLecheX86.F2.Prove.Kept.w2hi_of (ConLecheX86.F2.Prove.F7.isFv_of_view hv (fun _ _ => nofun)), ConLecheX86.Prove.Kept.dec32_def]

end ConLecheX86.F2.Prove.F7.Mask.Pj
