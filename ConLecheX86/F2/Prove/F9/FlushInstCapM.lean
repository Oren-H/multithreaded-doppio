import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Outer
import ConLecheX86.F2.Compose.OuterCap
import ConLecheX86.F2.Compose.OuterPins
import ConLecheX86.F2.Flush.TiledS2Flush
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.ClCheckCapSmall
import ConLecheX86.F2.Prove.F9.DeclStepInl
import ConLecheX86.F2.Prove.F9.FlushInstBnd
import ConLecheX86.F2.Prove.F9.FlushInstW
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.Compose.Outer
import ConLecheX86.F2.Prove.PinsC16.Compose.OuterPins
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM theOuterCM_cells theOuterCM_grows)
open ConLecheX86.F2.Compose.OuterCap (capWords)
open ConLecheX86.Model.Layout (S_SCR_BASE S_SCR_MARK S_TAPP_MARK S_TLAM_MARK S_TPI_MARK S_TGEN_MARK S_FLUSH_N
  S_PROMO_TOP S_PROMO_LIMIT S_SMALL S_ARENA_END S_ENV_SCAN)

namespace ConLecheX86.F2.Prove.F9.FlushInst
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.FlushInst

section
variable [X86WP.XHost] {L2 : ConLecheX86.Model.Lim2} (F11 Front : Outer L2) (M : LMap) (Lw : Nat)

/-- **The two cap words** at `theOuterCM`: `S_PROMO_TOP` and `S_SCR_BASE` of the cap ghost. -/
def capViewCM : CapView (theOuterCM F11 Front M Lw) where
  pt o := o.2.promoTop.toNat
  sb o := o.2.scrBase.toNat
  pt_grows _ _ _ _ h := by rw [(theOuterCM_grows.mp h).2]
  sb_grows _ _ _ _ h := by rw [(theOuterCM_grows.mp h).2]
  pl o := o.2.promoLimit.toNat
  pl_grows _ _ _ _ h := by rw [(theOuterCM_grows.mp h).2]
  es o := o.2.envScan
  es_grows _ _ _ _ h := by rw [(theOuterCM_grows.mp h).2]
  ae o := o.2.arenaEnd.toNat
  ae_grows _ _ _ _ h := by rw [(theOuterCM_grows.mp h).2]

/-- **The six boundary words in `theOuterCM`'s cells**; the rest is `theOuter`'s cells, the tied pure fact
`CapPureM` and the five other cap words. -/
def capCellsCM : CapCells (theOuterCM F11 Front M Lw) where
  small o := o.2.small
  smark o := o.2.scrMark
  mapp o := o.2.tappMark
  mlam o := o.2.tlamMark
  mpi o := o.2.tpiMark
  mgen o := o.2.tgenMark
  rest S B σ o := (F2.Compose.OuterAll.C16.theOuter F11 Front).cells S B σ o.1 ∗
    ⌜F2.Compose.OuterCap.CapPureM M Lw σ o.2⌝ ∗ ((S + 2048#64) ↦₆₄ o.2.scrBase) ∗
    ((S + 2096#64) ↦₆₄ o.2.flushN) ∗ ((S + 2104#64) ↦₆₄ o.2.promoTop) ∗
    ((S + 2112#64) ↦₆₄ o.2.promoLimit) ∗ ((S + 2192#64) ↦₆₄ o.2.arenaEnd) ∗
    ((S + 1272#64) ↦₆₄ o.2.envScan)
  cells_eq S B σ o := by
    rw [theOuterCM_cells]
    simp only [capWords, S_SCR_BASE, S_SCR_MARK, S_TAPP_MARK, S_TLAM_MARK, S_TPI_MARK, S_TGEN_MARK, S_FLUSH_N,
      S_PROMO_TOP, S_PROMO_LIMIT, S_SMALL, S_ARENA_END, S_ENV_SCAN]
    ac_rfl
  small_grows _ _ _ _ h := by rw [(theOuterCM_grows.mp h).2]

end

end ConLecheX86.F2.Prove.F9.FlushInst
