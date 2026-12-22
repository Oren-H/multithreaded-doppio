import ConLecheX86Text.Version9
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F7.WhnfCore
import ConLecheX86.F2.Prove.F7.KnotWc
import ConLecheX86.F2.Compose.Views

open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Knot.PlugWC

theorem whnfCoreMeetsAt [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version9.code ConLecheX86.Text.Version9.rodata] :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views,
  ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version9.fn.whnf_core k →
    ∀ {N : ConLecheX86.Prove.F7.WhnfCore.Needs},
    ConLecheX86.F2.Prove.F7.WhnfCore.Hyp (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) V.L2 N →
    ∀ n : Nat, ConLecheX86.F2.Prove.F7.KnotBelow
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) n →
      (ConLecheX86.F2.Prove.F7.whnfCoreC
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) n).Meets 0 (Kraken.Labels.label! "whnf_core") :=
  fun M _ _ V _ hk _ H n hb =>
    ConLecheX86.F2.Prove.F7.WhnfCore.whnf_core_meets (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) V.L2 hk H n hb

end ConLecheX86.F2.Compose.Knot.PlugWC
