import ConLecheX86Text.Version9
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.KnotWc
import ConLecheX86.F2.Prove.F7.WhnfCoreLemmas
import ConLecheX86.F2.Prove.F7.DefeqC
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.ReduceProjC
import ConLecheX86.F2.Prove.F7.ProjLit
import ConLecheX86.F2.Prove.F10.UnfoldWhnfC2
import ConLecheX86.F2.Prove.F7.RecEtaTeleC
import ConLecheX86.F2.Prove.F7.IotaBCallees
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.LitMajor
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Prove.F7.DefeqArms
import ConLecheX86.F2.Prove.F7.Offset
import ConLecheX86.F2.Prove.F7.Binders
import ConLecheX86.F2.Prove.F7.ReduceNatC
import ConLecheX86.F2.Prove.F7.UnfoldDefC
import ConLecheX86.F2.Prove.F7.RecEtaCertC
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.ProofIrrel
import ConLecheX86.F2.Prove.F5.MkAppNC2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F5.Wscoped2C
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.Prove.Store.Tables
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7eCode
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.WhnfCoreBase
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Prove.F7.WhnfCoreModel
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Kept.XGet
import ConLecheX86.F2.Prove.Lvl.LvlC
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Prove.Store.TabsZero
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Copy1

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Compose
open_if_ns ConLecheX86.Compose

open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

variable [XHost] (V : Views)

/-! ## The obligations that are not F7 contracts, one definition per function on the knot cycle -/

/-! ## The callees of the iota and reduction side that belong to other families -/

structure F7Shared [XHost] : Prop where
  spineLen : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len")
  spineFill : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill")
  hasLooseBVarIn : ConLecheX86.F2.Prove.F5.Read.hasLooseBVarInC.Meets 0
    (Kraken.Labels.label! "has_loose_bvar_in")
  wscoped : ConLecheX86.F2.Prove.F5.Wscoped2.wscoped2C.Meets 0 (Kraken.Labels.label! "wscoped")
  mkConst : ConLecheX86.F2.Prove.Store.MkConst.mkConstC.Meets 0 (Kraken.Labels.label! "st_mk_const")
  mkProj : ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 (Kraken.Labels.label! "st_mk_proj")

def DefeqArmsOut (n : Nat) : Prop :=
  (ConLecheX86.F2.Prove.F7.Arm.quickC V.K7 V.Knot n).Meets 0 (Kraken.Labels.label! "quick_defeq") ∧
  (ConLecheX86.F2.Prove.F7.Arm.lazyC V.K7 V.Knot n).Meets 0 (Kraken.Labels.label! "lazy_delta") ∧
  (ConLecheX86.F2.Prove.F7.Arm.pairC V.K7 V.Knot n).Meets 0 (Kraken.Labels.label! "defeq_proj_pair") ∧
  (armC V.K7 V.Knot M3c.defeqStuckHF2 n).Meets 0 (Kraken.Labels.label! "defeq_stuck")

/-- `rec_eta_tele`'s callees that are not F7 functions: the five off-cycle makers in knot form, under one
unguarded need of at most 64 KiB. -/
def RecEtaTeleOut : Prop :=
  ∃ nd : Nat, nd ≤ 65536 ∧
    (mkFVarK V.K7 nd).Meets 0 (Kraken.Labels.label! "st_mk_fvar") ∧
    (inst1K V.K7 nd).Meets 0 (Kraken.Labels.label! "inst1_m") ∧
    (mkAppK V.K7 nd).Meets 0 (Kraken.Labels.label! "st_mk_app") ∧
    (abs1K V.K7 nd).Meets 0 (Kraken.Labels.label! "abs1") ∧
    (mkLamK V.K7 nd).Meets 0 (Kraken.Labels.label! "st_mk_lam")

/-! ## F7's fields -/

/-! ## The knot closed: the cycle's five contracts at every rank, and at the checker's rank -/

namespace AllF7

variable {code ro : Program} {V : Views}

end AllF7

end ConLecheX86.F2.Compose
