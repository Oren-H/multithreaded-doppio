import ConLecheX86.F2.Prove.F7.ByteLitC
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F7.KnotWc
import ConLecheX86.F2.Compose.Views

open Kraken.X64

open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Knot.PlugLit

/-- **`reduce_byte` at every rank under the knot**, at the map's view. -/
abbrev ReduceByteAt [X86WP.XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) :
    Prop :=
  ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) (f + 1) →
    (ConLecheX86.F2.Prove.F7.reduceByteC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) f).Meets 0 (Kraken.Labels.label! "reduce_byte")

/-- **`lit_proj`** at the map's view with its environment, with its room. -/
abbrev LitProjAt [X86WP.XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) :
    Prop :=
  ∃ nd : Nat, nd ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    (ConLecheX86.F2.Prove.F7.litProjK
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nd).Meets 0
      (Kraken.Labels.label! "lit_proj")

/-- **`lit_type`** at the map's view with its environment, with its room and the caller's frame above it. -/
abbrev LitTypeAt [X86WP.XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) :
    Prop :=
  ∃ nd : Nat, nd + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    (ConLecheX86.F2.Prove.F7.litTypeK
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nd).Meets 0
      (Kraken.Labels.label! "lit_type")

end ConLecheX86.F2.Compose.Knot.PlugLit
