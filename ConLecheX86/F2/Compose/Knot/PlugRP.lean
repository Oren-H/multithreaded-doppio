import ConLecheX86.F2.Compose.Knot.PlugLitDefs
import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F7.ReduceProjMain
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.Env.EnvFindProj
import ConLecheX86.F2.Prove.F7.KnotWc
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.BridgeF7
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.Env.EnvFindText

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Knot.PlugRP

/-- `reduce_proj`'s callee at a literal of bytes, `lit_proj`, at the map's view (`withEnv` of the whole view). -/
abbrev ProjLeavesAt [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) :
    Prop :=
  ConLecheX86.F2.Compose.Knot.PlugLit.LitProjAt M V

theorem reduceProjAt_of [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) (hlit : ProjLeavesAt M V) :
  ∃ nr : Nat, nr + 128 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) (f + 1) →
      (ConLecheX86.F2.Prove.F7.WhnfCore.rpC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) nr f).Meets 0 (Kraken.Labels.label! "reduce_proj") := by
  obtain ⟨_kr, hr⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_reduce_proj
  obtain ⟨_ke, he⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_env_find
  obtain ⟨nd, hnd, hlp⟩ := hlit
  refine ⟨0, by decide, fun f _ => ?_⟩
  exact ConLecheX86.F2.Compose.BridgeF7.whnfCore_rp_of_rp
    (ConLecheX86.F2.Prove.F7.ReduceProj.reduce_proj_meets (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) hr f hnd hlp
      (ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets he))

theorem reduceProjAt [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (hlit : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ProjLeavesAt M V) :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views,
  ∃ nr : Nat, nr + 128 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) (f + 1) →
      (ConLecheX86.F2.Prove.F7.WhnfCore.rpC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) nr f).Meets 0 (Kraken.Labels.label! "reduce_proj") :=
  fun M _ hM V => reduceProjAt_of M V (hlit M hM V)

end ConLecheX86.F2.Compose.Knot.PlugRP
