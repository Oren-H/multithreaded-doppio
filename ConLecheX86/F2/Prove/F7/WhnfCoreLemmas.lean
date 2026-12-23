import ConLecheX86.F2.Prove.F7.WhnfCoreBase
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.WhnfCoreLemmas
import ConLecheX86.F2.Prove.Head.ProjC
import ConLecheX86.Hand.Prove.F7.WcT2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLeche

open ConLecheX86.Hand.Model.ProjLazy
open ConLecheX86.Link.Head (whnfCoreLoopWF2 whnfCoreStepWF2 wmProjHF2 wmPm WmFns)

namespace ConLecheX86.F2.Prove.F7.WhnfCore

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore
open ConLecheX86.F2.Prove.F7

structure Hyp [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : WcL)
    (N : ConLecheX86.Prove.F7.WhnfCore.Needs) : Prop where
  get : (wgetC W N.ng).Meets 0 (Kraken.Labels.label! "kr_wcore_get")
  put : (wputC W L N.np).Meets 0 (Kraken.Labels.label! "kr_wcore_put")
  mkn : (mkAppNK W N.nm).Meets 0 (Kraken.Labels.label! "mk_app_n")
  rp : ∀ f, KnotBelow (KView.withEnv W) K (f + 1) →
    (rpC W K N.nr f).Meets 0 (Kraken.Labels.label! "reduce_proj")
  ir : ∀ f, KnotBelow (KView.withEnv W) K (f + 1) →
    (irC W K N.ni f).Meets 0 (Kraken.Labels.label! "iota_rec")
  irr : (instRevRangeK (KView.withEnv W) N.nrr).Meets 0 (Kraken.Labels.label! "inst_rev_range_m")
  i1 : (inst1K (KView.withEnv W) N.n1).Meets 0 (Kraken.Labels.label! "inst1_m")
  sl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len")
  sf : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill")
  ef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")
  hng : N.ng + 128 ≤ cStackSlack
  hnp : N.np + 128 ≤ cStackSlack
  hnm : N.nm + 128 ≤ cStackSlack
  hnr : N.nr + 128 ≤ cStackSlack
  hni : N.ni + 128 ≤ cStackSlack
  hnrr : N.nrr + 128 ≤ cStackSlack
  hn1 : N.n1 + 128 ≤ cStackSlack
  hKC : ∀ fe f e c d i, (K fe (f + 1) e).whnfCore c d i =
    whnfCoreLoopWF2 L.lim L.C fe e (K fe f e) d c whnfCoreLoopFuel [] i
  pl : ∀ f, KnotBelow (KView.withEnv W) K (f + 1) →
    (ConLecheX86.F2.Prove.Head.wmProjC L.lim W K L.C 0 f f).Meets 0 (Kraken.Labels.label! "wm_proj")
  t2 : ConLecheX86.Hand.Prove.F7.WcT2.WcT2 (KView.withEnv W) (fun fe e => ConLecheX86.Model.probeU fe e .whnfCore)

section

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : WcL)

abbrev Reg (n : Nat) (y : KArgs (KView.withEnv W) ConLecheX86.Prove.F7.HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (j : ConLecheX86.F2.Prove.F7.WhnfCore.Cut (KView.withEnv W)) : Prop :=
  (cuts W K L n y R ra t).Region ((whnfCoreC (KView.withEnv W) K n).Outcome 0 y R ra t) j

end

end ConLecheX86.F2.Prove.F7.WhnfCore
