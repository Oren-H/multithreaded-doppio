import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F7.ReduceNatTop
import ConLecheX86.F2.Prove.F7.RnViewM
import ConLecheX86.F2.Prove.F7.KnotWc
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Knot.PlugLitDefs

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Knot.PlugRN

/-- The callees `reduce_nat`'s routine theorem takes, in the knot form at the map's view, at need `nd`. -/
abbrev RnCalleesAt [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (nd : Nat) : Prop :=
  (ConLecheX86.F2.Prove.F7.ReduceNat.litNatK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) nd).Meets 0
      (Kraken.Labels.label! "lit_ok") ∧
    (ConLecheX86.F2.Prove.F7.ReduceNat.succK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) nd).Meets 0
      (Kraken.Labels.label! "nat_succ") ∧
    (ConLecheX86.F2.Prove.F7.ReduceNat.binopK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) nd).Meets 0
      (Kraken.Labels.label! "nat_binop") ∧
    (ConLecheX86.F2.Prove.F7.mkNatLitK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) nd).Meets 0
      (Kraken.Labels.label! "st_mk_natlit") ∧
    ConLecheX86.F2.Compose.Knot.PlugLit.ReduceByteAt M V

theorem reduceNatAt_of [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (hcal : ∃ nd, nd ≤ 65536 ∧ RnCalleesAt M V nd) :
  ∃ nr : Nat, nr + 48 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) (f + 1) →
      (ConLecheX86.F2.Prove.F7.Whnf.rnC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) nr f).Meets 0 (Kraken.Labels.label! "reduce_nat") := by
  obtain ⟨_kr, hr⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_reduce_nat
  obtain ⟨nd, hnd, hlit, hsucc, hbin, hmk, hrb⟩ := hcal
  refine ⟨0, by decide, fun f hb => ?_⟩
  exact ConLecheX86.F2.Prove.F7.ReduceNat.reduce_nat_meets_text
    (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) hr
    (ConLecheX86.F2.Prove.F7.ReduceNat.ViewFlagsM.rnView_of_whole M V.WL) nd hnd hlit hsucc hbin hmk f hb (hrb f hb)

theorem reduceNatAt [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (hcal : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ∃ nd, nd ≤ 65536 ∧ RnCalleesAt M V nd) :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views,
  ∃ nr : Nat, nr + 48 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) (f + 1) →
      (ConLecheX86.F2.Prove.F7.Whnf.rnC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) nr f).Meets 0 (Kraken.Labels.label! "reduce_nat") :=
  fun M _ hM V => reduceNatAt_of M V (hcal M hM V)

end ConLecheX86.F2.Compose.Knot.PlugRN
