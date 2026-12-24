import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Compose.Closed.HdbodyC3M
import ConLecheX86.F2.Prove.F7.WcSlotHead
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.F5.SpineText2
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part4

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Knot.PlugDB

/-- **`defeq_body` at every map**, relative to `hW`, `hlv`, `hpw`, `oA`. -/
theorem hdbodyAt [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (hW : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb → ∀ V : ConLecheX86.F2.Compose.Views,
      ConLecheX86.F2.Prove.F7.DefeqC.NatNameSlot (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL))
    (hlv : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb → ∀ V : ConLecheX86.F2.Compose.Views,
      ∀ m : Nat, (ConLecheX86.F2.Prove.F7.lvlEquivC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) m).Meets 0
        (Kraken.Labels.label! "lvl_equiv"))
    (hpw : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb → ∀ V : ConLecheX86.F2.Compose.Views,
      (ConLecheX86.F2.Prove.F7.propPwC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) 288).Meets 0
        (Kraken.Labels.label! "prop_pw"))
    (oA : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb → ∀ V : ConLecheX86.F2.Compose.Views,
      ∀ g : Nat, ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) (g + 1) → ConLecheX86.F2.Compose.BodyBelowM M V.WL g →
        ConLecheX86.F2.Compose.DefeqArmsOutM M V.WL g) :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views,
  ∀ f : Nat, 1 ≤ f → ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL)
      (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) (f + 1) →
    (ConLecheX86.F2.Prove.F7.V13.armNeC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL)
      (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2)
      (ConLecheX86.F2.Prove.F7.DefeqStated.bodyU (ConLecheX86.F2.Prove.Head.UWm V.L2)) f).Meets 0
      (Kraken.Labels.label! "defeq_body") := by
  intro M _ hM V
  obtain ⟨_ke, he⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_env_find
  obtain ⟨_ks, hs⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_spine
  exact ConLecheX86.F2.Compose.Closed.HdbodyC3M.hdbody_c3M_of (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2)
    (ConLecheX86.F2.Prove.Head.UWm V.L2) M V (hW M hM V)
    (ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets he) (ConLecheX86.F2.Prove.F5.Spine.spine_len_meets_f2 hs)
    (hlv M hM V) (hpw M hM V) (oA M hM V)
    (ConLecheX86.F2.Prove.F7.DefeqLazy.wcSlot_km V.L2)

end ConLecheX86.F2.Compose.Knot.PlugDB
