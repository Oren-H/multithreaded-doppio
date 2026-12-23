import ConLecheX86.F2.Prove.F11.Nest.CtorsRoot
import ConLecheX86.F2.Prove.F11.Nest.CtorsMin
import ConLecheX86.F2.Prove.F11.Nest.CtorsU4
import ConLecheX86.F2.Prove.F11.Nest.CtorsRes
import ConLecheX86.F2.Prove.F11.Nest.Ctors
import ConLecheX86.F2.Prove.F11.Nest.CtorsNf
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Compose.Bridge.KeptLbv
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Leaf.CloseTele
import ConLecheX86.F2.Prove.F11.Leaf.CloseTeleCode
import ConLecheX86.F2.Prove.F11.Leaf.CloseTeleModel
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.CrCode
import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.UcCrForm
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.PmGet
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Kept.XGet
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Nest.CtorsMeets
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest

open ConLecheX86.F2.Prove.F11.Nest.CtorsCuts
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest
open ConLecheX86.F2.Compose.Bridge.Kept (KeptKRel KeptLbv)

variable [XHost] (T : TierI)

/-- **`ib_nest_ctors` at the root frame** (the shape of `cycle_meets`' `hR`): the fields at every fuel give
`ncsCroot T EL nd`. No region is open. -/
theorem ib_nest_ctors_root_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k)
    (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd c : Nat) (hndS : nd + 112 ≤ cStackSlack) (hc : c + 112 ≤ cStackSlack)
    (hnn : G0.nameNodupC.Meets 0 (Kraken.Labels.label! "ib_name_nodup"))
    (hil : (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T EL c).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hcr : (ncrKC T c).Meets 0 (Kraken.Labels.label! "ib_nest_crest"))
    (hin : (inferC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "infer"))
    (hes : (ensureSortKC T c).Meets 0 (Kraken.Labels.label! "ensure_sort"))
    (hwf : (walkFuelK T c).Meets 0 (Kraken.Labels.label! "ib_walk_fuel"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hct : (ConLecheX86.F2.Prove.F11.Leaf.closeTeleG T c).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
    (hsu : (@ConLecheX86.F2.Prove.F11.G0.structUsedLaterC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_struct_used_later"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : (ConLecheX86.F2.Prove.F11.G2.spineFillG T c).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hno : (nestOccROK T c).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hnf : (ConLecheX86.F2.Prove.F11.NestSt.CtorNf.ctorNfKC T c).Meets 0 (Kraken.Labels.label! "ib_nest_ctor_nf"))
    {L2 : Lim2} (K : KeptKRel L2 T.V) (L : KeptLbv L2 T.V K) :
    (∀ f, (nfdCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_fields")) →
      (ncsCroot T EL nd).Meets 0 (Kraken.Labels.label! "ib_nest_ctors") :=
  root_meets_of_regions T hk EL nd c hndS hc hnn hil hcr hin hes hwf hal hct hsu hsl hsf hno hnf
    (CtorsRoot.Regions.r_entry T EL nd true 0) (CtorsRoot.Regions.r_loop T EL nd true 0)
    (CtorsRoot.Regions.r_min T EL nd c true 0)
    (CtorsRoot.Regions.r_fuel T EL nd c true 0) (CtorsU4.r_u4 T EL nd true 0 K L) (Ctors.r_u4n T EL nd true 0)
    (CtorsRes.r_res T EL nd c true 0) (CtorsRes.r_rocc T EL nd c true 0)
    (CtorsNf.r_nf T EL nd c true 0)

/-- **`ib_nest_ctors` inside a frame** at fuel at most `f` (the shape of `cycle_induct`'s `hS`): the fields at
`f` give `ncsCf T EL nd f`. No region is open. -/
theorem ib_nest_ctors_nonroot_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k)
    (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd c f : Nat) (hndS : nd + 112 ≤ cStackSlack) (hc : c + 112 ≤ cStackSlack)
    (hnn : G0.nameNodupC.Meets 0 (Kraken.Labels.label! "ib_name_nodup"))
    (hil : (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T EL c).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hcr : (ncrKC T c).Meets 0 (Kraken.Labels.label! "ib_nest_crest"))
    (hin : (inferC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "infer"))
    (hes : (ensureSortKC T c).Meets 0 (Kraken.Labels.label! "ensure_sort"))
    (hwf : (walkFuelK T c).Meets 0 (Kraken.Labels.label! "ib_walk_fuel"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hct : (ConLecheX86.F2.Prove.F11.Leaf.closeTeleG T c).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
    (hsu : (@ConLecheX86.F2.Prove.F11.G0.structUsedLaterC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_struct_used_later"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : (ConLecheX86.F2.Prove.F11.G2.spineFillG T c).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hno : (nestOccROK T c).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hnf : (ConLecheX86.F2.Prove.F11.NestSt.CtorNf.ctorNfKC T c).Meets 0 (Kraken.Labels.label! "ib_nest_ctor_nf"))
    {L2 : Lim2} (K : KeptKRel L2 T.V) (L : KeptLbv L2 T.V K) :
    (nfdCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_fields") →
      (ncsCf T EL nd f).Meets 0 (Kraken.Labels.label! "ib_nest_ctors") :=
  nonroot_meets_of_regions T hk EL nd c f hndS hc hnn hil hcr hin hes hwf hal hct hsu hsl hsf hno hnf
    (CtorsRoot.Regions.r_entry T EL nd false f) (CtorsRoot.Regions.r_loop T EL nd false f)
    (CtorsRoot.Regions.r_min T EL nd c false f)
    (CtorsRoot.Regions.r_fuel T EL nd c false f) (CtorsU4.r_u4 T EL nd false f K L) (Ctors.r_u4n T EL nd false f)
    (CtorsRes.r_res T EL nd c false f) (CtorsRes.r_rocc T EL nd c false f)
    (CtorsNf.r_nf T EL nd c false f)

/-! ## The two conclusions are what the cycle asks of `ib_nest_ctors` -/

end ConLecheX86.F2.Prove.F11.Nest.CtorsMeets
