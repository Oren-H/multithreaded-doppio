import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.F7.Infer.WantSig
import ConLecheX86.Prove.F7.Knot
import ConLecheX86.Prove.F7.Whnf
import ConLecheX86.Prove.F7.Infer.Entry
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.Prove.F7.ProofIrrel
import ConLecheX86.Prove.View.Whole
import ConLecheX86.M4a.Real
import ConLecheX86.Prove.F7.WhnfCoreLemmas
import ConLecheX86.Prove.F7.MajorC
import ConLecheX86.Prove.F7.ReduceProjC
import ConLecheX86.Prove.F7.ProjLit
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.KOut
import ConLecheX86.M3c.Defeq
import ConLecheX86.Prove.F7.IotaBCallees
import ConLecheX86.Prove.F7.Binders
import ConLecheX86.Prove.F5.MkAppNC
import ConLecheX86.F2.Compose.FieldsF7
import ConLecheX86.Compose.TierF11
import ConLecheX86.Prove.View.WholeM
import ConLecheX86.F2.Compose.Bridge.KnotArmsM
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Outer
import ConLecheX86.F2.Compose.TierF11
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.M4a.IfaceWholeFacts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.DefeqArms
import ConLecheX86.F2.Prove.F7.DefeqC
import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.RecEtaTeleC
import ConLecheX86.F2.Prove.F7.ReduceNatC
import ConLecheX86.F2.Prove.F7.UnfoldDefC
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.WhnfCoreBase
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Prove.F7.WhnfCoreModel
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeM

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F0.LayoutMap

namespace ConLecheX86.F2.Compose.KnotM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.KnotM

open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.View (WholeLaws)

/-- **The five per-function facts and the `defeq_e` step, at a small map's knot view**: `F7.knot_all`'s six
hypotheses, bundled under one name. A NEW structure at the map view, not a re-packing of `AllF7`. -/
structure KnotFnsM [XHost] {L2 : Lim2} (M : LMap) (L : WholeLaws L2) : Prop where
  /-- `whnf_core` at rank `n` from the family below `n`. -/
  whnf_core : ∀ (n : Nat), KnotBelow (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n →
    (whnfCoreC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n).Meets 0 (Kraken.Labels.label! "whnf_core")
  /-- `whnf` at rank `n` from the family below `n`. -/
  whnf : ∀ (n : Nat), KnotBelow (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n →
    (whnfC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n).Meets 0 (Kraken.Labels.label! "whnf")
  /-- `infer` at rank `n` from the family below `n`. -/
  infer : ∀ (n : Nat), KnotBelow (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n →
    (inferC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n).Meets 0 (Kraken.Labels.label! "infer")
  /-- `defeq` at rank `n` from the family below `n`. -/
  defeq : ∀ (n : Nat), KnotBelow (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n →
    (defeqC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n).Meets 0 (Kraken.Labels.label! "defeq")
  /-- `defeq_e` rides on `defeq` AT THE SAME RANK. -/
  defeq_e : ∀ (n : Nat), (defeqC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n).Meets 0 (Kraken.Labels.label! "defeq") →
    (defeqEC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n).Meets 0 (Kraken.Labels.label! "defeq_e")
  /-- `infer_nio` at rank `n` from the family below `n`. -/
  infer_nio : ∀ (n : Nat), KnotBelow (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n →
    (inferNioC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n).Meets 0 (Kraken.Labels.label! "infer_nio")
  asks_infer : ∀ (n : Nat), (inferC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n).Meets 0 (Kraken.Labels.label! "infer") →
    (asksInferC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n).Meets 0 (Kraken.Labels.label! "asks_infer")
  /-- `infer_body` at a lambda with a wanted type `P`, at rank `n` from the family up to `n`: called by `value_check`, no entry of
  the knot. -/
  infer_lam : ∀ (n : Nat), KnotBelow (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) (n + 1) → ∀ P : Handle,
    (ConLecheX86.F2.Prove.F7.Infer.Body.lamWC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) P n).Meets 0
      (Kraken.Labels.label! "infer_body")

/-- **THE KNOT AT EVERY RANK AT A SMALL MAP'S VIEW**: `F7.knot_all` at `KnotArmsM.KV M L`. -/
theorem knot_c3M [XHost] {L2 : Lim2} (M : LMap) (L : WholeLaws L2) (F : KnotFnsM M L) :
    ∀ n, KnotMeets (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n :=
  F2.Prove.F7.knot_all (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
    (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) F.whnf_core F.whnf F.infer F.defeq F.defeq_e F.infer_nio F.asks_infer

theorem knotBelowM [XHost] {L2 : Lim2} (M : LMap) (L : WholeLaws L2) (F : KnotFnsM M L) (n : Nat) :
    KnotBelow (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n :=
  fun m _ => knot_c3M M L F m

/-! ## The five projections, each at every rank -/

/-- `infer` meets its contract at every rank at the map's view. -/
theorem inferMeetsM [XHost] {L2 : Lim2} (M : LMap) (L : WholeLaws L2) (F : KnotFnsM M L) (n : Nat) :
    (inferC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n).Meets 0 (Kraken.Labels.label! "infer") :=
  (knot_c3M M L F n).infer

/-- `whnf` meets its contract at every rank at the map's view. -/
theorem whnfMeetsM [XHost] {L2 : Lim2} (M : LMap) (L : WholeLaws L2) (F : KnotFnsM M L) (n : Nat) :
    (whnfC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n).Meets 0 (Kraken.Labels.label! "whnf") :=
  (knot_c3M M L F n).whnf

/-- `defeq` meets its contract at every rank at the map's view. -/
theorem defeqMeetsM [XHost] {L2 : Lim2} (M : LMap) (L : WholeLaws L2) (F : KnotFnsM M L) (n : Nat) :
    (defeqC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n).Meets 0 (Kraken.Labels.label! "defeq") :=
  (knot_c3M M L F n).defeq

theorem whnf_at_fuelTop [XHost] {L2 : Lim2} (M : LMap) (L : WholeLaws L2) (F : KnotFnsM M L) :
    (whnfC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "whnf") :=
  whnfMeetsM M L F ConLecheX86.Prove.F7.fuelTop

theorem infer_at_fuelTop [XHost] {L2 : Lim2} (M : LMap) (L : WholeLaws L2) (F : KnotFnsM M L) :
    (inferC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "infer") :=
  inferMeetsM M L F ConLecheX86.Prove.F7.fuelTop

/-- `infer_body` at a lambda with a wanted type, at the same view, knot and rank. -/
theorem infer_lam_at_fuelTop [XHost] {L2 : Lim2} (M : LMap) (L : WholeLaws L2) (F : KnotFnsM M L) (P : Handle) :
    (ConLecheX86.F2.Prove.F7.Infer.Body.lamWC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) P ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "infer_body") :=
  F.infer_lam ConLecheX86.Prove.F7.fuelTop (knotBelowM M L F (ConLecheX86.Prove.F7.fuelTop + 1)) P

theorem defeq_at_fuelTop [XHost] {L2 : Lim2} (M : LMap) (L : WholeLaws L2) (F : KnotFnsM M L) :
    (defeqC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "defeq") :=
  defeqMeetsM M L F ConLecheX86.Prove.F7.fuelTop

/-! Axiom guards: every theorem of this file on the three standard axioms. -/
