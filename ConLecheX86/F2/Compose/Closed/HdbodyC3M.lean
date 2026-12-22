import ConLecheX86Text.Version9
import ConLecheX86.F2.Prove.F7.DefeqStated
import ConLecheX86.F2.Prove.F7.DefeqBody
import ConLecheX86.F2.Prove.F7.KnotWc
import ConLecheX86.F2.Compose.Bridge.KnotArmsM
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.F7.ProofIrrel
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.View.HView
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Supply.DefeqArmsM
import ConLecheX86.F2.Compose.Supply.DefeqLazyM
import ConLecheX86.F2.Compose.Closed.env_find
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.Compose.HostOf
import ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC

open X86WP X86WP.Mech X86WP.Heap SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Closed.HdbodyC3M

theorem hdbody_c3M [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version9.code ConLecheX86.Text.Version9.rodata]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (hW : ConLecheX86.F2.Prove.F7.DefeqC.NatNameSlot (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL))
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (x_lz : ∀ g : Nat, ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) (g + 1) →
      (ConLecheX86.F2.Prove.F7.armC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2)
        (fun e k fe => M3c.defeqLazyGHF2 e k fe (M3c.propIrrelSHF2 k fe) (M3c.lazyDeltaStepFHF2 e k fe)) g).Meets 0
        (Kraken.Labels.label! "defeq_lazy")) :
    ∀ f : Nat, ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) (f + 1) →
      (ConLecheX86.F2.Prove.F7.armC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2)
        (fun e k fe => M3c.defeqBodyBGF2 (fun _ k => M3c.propIrrelSHF2 k fe)
          (fun e k => M3c.lazyDeltaStepFHF2 e k fe) fe e k) f).Meets 0
        (Kraken.Labels.label! "defeq_body") := by
  intro f hb
  obtain ⟨kd, hd⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_defeq
  exact ConLecheX86.F2.Prove.F7.DefeqBody.defeq_body_meets_f2 _ _ hd f (hb f (Nat.lt_succ_self f))
    (nt := 40) (na := 24)
    (by simp only [ConLecheX86.Prove.F7.cStackSlack]; omega)
    (by simp only [ConLecheX86.Prove.F7.cStackSlack]; omega)
    (ConLecheX86.F2.Prove.F7.DefeqStated.defeq_ctor_target_meets hd
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) hW hef hsl 40 (Nat.le_refl 40))
    (ConLecheX86.F2.Prove.F7.DefeqStated.defeq_ctor_against_meets hd
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) hef hsl 24 (Nat.le_refl 24))
    (x_lz f hb)

theorem lzero_KV [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ConLecheX86.F2.Prove.F7.LZeroSlot (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) :=
  fun _ _ _ _ hok hh => ConLecheX86.F2.Prove.View.lzero_of_hOKW hok hh

theorem proofIrrel_c3V [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version9.code ConLecheX86.Text.Version9.rodata]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (hlv : ∀ m : Nat, (ConLecheX86.F2.Prove.F7.lvlEquivC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) m).Meets 0
      (Kraken.Labels.label! "lvl_equiv")) :
    ∀ n, ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) (n + 1) →
      (ConLecheX86.F2.Prove.F7.armC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) ConLecheX86.F2.Prove.F7.ProofIrrel.proofIrrelA n).Meets 0
        (Kraken.Labels.label! "proof_irrel") := by
  intro n hb
  obtain ⟨_, hp⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_proof_irrel
  exact ConLecheX86.F2.Prove.F7.ProofIrrel.proof_irrel_meets _ _ hp n (hb n (Nat.lt_succ_self n)) (hlv n)
    (lzero_KV M V.WL)

theorem hdbody_c3M_of [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version9.code ConLecheX86.Text.Version9.rodata]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (hW : ConLecheX86.F2.Prove.F7.DefeqC.NatNameSlot (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL))
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hlv : ∀ m : Nat, (ConLecheX86.F2.Prove.F7.lvlEquivC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) m).Meets 0
      (Kraken.Labels.label! "lvl_equiv"))
    (hpw : (ConLecheX86.F2.Prove.F7.propPwC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) 288).Meets 0
      (Kraken.Labels.label! "prop_pw"))
    (oA : ∀ g : Nat, ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) (g + 1) → ConLecheX86.F2.Compose.DefeqArmsOutM M V.WL g) :
    ∀ f : Nat, ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) (f + 1) →
      (ConLecheX86.F2.Prove.F7.armC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2)
        (fun e k fe => M3c.defeqBodyBGF2 (fun _ k => M3c.propIrrelSHF2 k fe)
          (fun e k => M3c.lazyDeltaStepFHF2 e k fe) fe e k) f).Meets 0
        (Kraken.Labels.label! "defeq_body") := by
  refine hdbody_c3M M V hW hef hsl ?_
  intro g hbg
  obtain ⟨_, hd⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_defeq
  exact ConLecheX86.F2.Compose.defeqLazy_ofM M V.WL hd g hbg (oA g hbg) hpw
    (by simp only [ConLecheX86.Prove.F7.cStackSlack]; omega) (proofIrrel_c3V M V hlv g hbg) hsl

end ConLecheX86.F2.Compose.Closed.HdbodyC3M

namespace ConLecheX86.F2.Compose.Supply.DefeqArmsM
open Kraken.X64.Parser
open ConLecheX86.Prove.Store ConLeche
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)
open ConLecheX86.F2.Prove.View (WholeLaws)
open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Compose (Views F7Shared DefeqArmsOut DefeqArmsOutM)
open ConLecheX86.F2.Compose.Bridge.KnotArmsM (KV)
open ConLecheX86.F2.Prove.F7.KnotWc (Km)

end ConLecheX86.F2.Compose.Supply.DefeqArmsM
