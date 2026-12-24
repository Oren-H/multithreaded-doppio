import ConLecheX86.F2.Compose.Knot.PlugRNC

open Kraken.X64

open X86WP X86WP.Mech
open ConLecheX86.Model
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View

namespace ConLecheX86.F2.Compose.Supply.RunSupplyMk

variable [XHost]

/-- **The field `nat`**: `reduce_nat` at rank `n`, under the knot below `n + 1`. -/
theorem nat_supply [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (hM : M.Is Lb) (V : ConLecheX86.F2.Compose.Views) (n : Nat)
    (hb : ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) (n + 1)) :
    ∃ nr, nr + 48 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
      (ConLecheX86.F2.Prove.F7.Whnf.rnC (KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) nr n).Meets 0
        (Kraken.Labels.label! "reduce_nat") := by
  obtain ⟨nr, h1, h2⟩ := ConLecheX86.F2.Compose.Knot.PlugRNC.reduceNatAt_closed M hM V
  exact ⟨nr, h1, h2 n hb⟩

end ConLecheX86.F2.Compose.Supply.RunSupplyMk
