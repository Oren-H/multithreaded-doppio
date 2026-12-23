import ConLecheX86.F2.Prove.F9.ClCheckCapSmall
import ConLecheX86.F2.Compose.OuterCap
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Outer
import ConLecheX86.F2.Compose.OuterPins
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.Compose.Outer
import ConLecheX86.F2.Prove.PinsC16.Compose.OuterPins
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Store.Views2
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeMR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR topW)
open ConLecheX86.Prove.F9.IfaceWhole (EnvCellsR)
open ConLecheX86.Model (Lim2)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F0.Layout (cellsAt nb)
open ConLecheX86.F2.Flush.Tiers (Args reads inWords)
open ConLecheX86.Compose.OuterCap (CapG)
open ConLecheX86.F2.Compose.OuterCap (CapPureM capOuterM theOuterCM theOuterCM_cells capWords)

namespace ConLecheX86.F2.Prove.F9.ClCheckCap
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.ClCheckCap

section
variable [XHost] {L2 : Lim2} (F11 Front : Outer L2) (Mc : LMap) (Ln : Nat)

/-- **The eight words' values** at a laid-out state: `S_SMALL` and `S_ARENA_END` from the cap ghost, the arena top
`P` the image's top, and the six other words `cap_tiers` may write at the image's limit, the image's limit less 3
(`S_ARENA_LIMIT_APP`) and the cap ghost's values. -/
def twCM (_σ : St L2) (g : DG (theOuterCM F11 Front Mc Ln)) : Args where
  small := g.o.2.small.toNat
  P := g.w.img.top
  A := g.o.2.arenaEnd.toNat
  old off :=
    if off = ConLecheX86.Model.Layout.S_ARENA_LIMIT then BitVec.ofNat 64 g.w.img.limit
    else if off = ConLecheX86.F2.Flush.Tiers.R0CAP16.S_ARENA_LIMIT_APP then BitVec.ofNat 64 (g.w.img.limit - 3)
    else if off = ConLecheX86.Model.Layout.S_PROMO_TOP then g.o.2.promoTop
    else if off = ConLecheX86.Model.Layout.S_PROMO_LIMIT then g.o.2.promoLimit
    else if off = ConLecheX86.Model.Layout.S_SCR_BASE then g.o.2.scrBase
    else g.o.2.scrMark

/-- **The view without the eight words**: its two pure parts (the view's `PureW` and the cap words' `CapPure`),
then every cell of `VW` but the eight. -/
def VTCM (M : LMap) (S B : BitVec 64) (σ : St L2) (g : DG (theOuterCM F11 Front Mc Ln)) : SepProp :=
  ⌜F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front Mc Ln) M S B σ g⌝ ∗ (⌜CapPureM Mc Ln σ g.o.2⌝ ∗
    (((S + 1256#64) ↦₆₄ topW (theOuterCM F11 Front Mc Ln) S B g) ∗ (X86WP.Heap.pointsToWords32 B g.w.img.us) ∗
      ConLecheX86.Prove.Store.HotCellsApp2 S g.w.img.tapp ∗
      ConLecheX86.Prove.Store.HotCellsLam2 S g.w.img.tlam ∗
      ConLecheX86.Prove.Store.HotCellsPi2 S g.w.img.tpi ∗
      F2.Prove.View.wT.cells S g.w.tv ∗ EnvCellsR S g.w.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs ∗ F2.Prove.View.WholeM.keptCellsW M S B g.w.kept ∗
      ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗
      (F2.Compose.OuterAll.C16.theOuter F11 Front).cells S B σ g.o.1 ∗
      ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_TAPP_MARK) ↦₆₄ g.o.2.tappMark) ∗
      ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_TLAM_MARK) ↦₆₄ g.o.2.tlamMark) ∗
      ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_TPI_MARK) ↦₆₄ g.o.2.tpiMark) ∗
      ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_TGEN_MARK) ↦₆₄ g.o.2.tgenMark) ∗
      ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_FLUSH_N) ↦₆₄ g.o.2.flushN) ∗
      ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_ENV_SCAN) ↦₆₄ g.o.2.envScan)))

private def eightCM (S : BitVec 64) (σ : St L2) (g : DG (theOuterCM F11 Front Mc Ln)) : SepProp :=
  reads S (twCM F11 Front Mc Ln σ g) ∗ cellsAt S (inWords (twCM F11 Front Mc Ln σ g))

/-- The view without its pure parts and the eight words (`VTCM` after its two pure parts). -/
private def restCM (M : LMap) (S B : BitVec 64) (σ : St L2) (g : DG (theOuterCM F11 Front Mc Ln)) : SepProp :=
  ((S + 1256#64) ↦₆₄ topW (theOuterCM F11 Front Mc Ln) S B g) ∗ (X86WP.Heap.pointsToWords32 B g.w.img.us) ∗
    ConLecheX86.Prove.Store.HotCellsApp2 S g.w.img.tapp ∗
    ConLecheX86.Prove.Store.HotCellsLam2 S g.w.img.tlam ∗
    ConLecheX86.Prove.Store.HotCellsPi2 S g.w.img.tpi ∗
    F2.Prove.View.wT.cells S g.w.tv ∗ EnvCellsR S g.w.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs ∗ F2.Prove.View.WholeM.keptCellsW M S B g.w.kept ∗
    ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗
    (F2.Compose.OuterAll.C16.theOuter F11 Front).cells S B σ g.o.1 ∗
    ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_TAPP_MARK) ↦₆₄ g.o.2.tappMark) ∗
    ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_TLAM_MARK) ↦₆₄ g.o.2.tlamMark) ∗
    ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_TPI_MARK) ↦₆₄ g.o.2.tpiMark) ∗
    ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_TGEN_MARK) ↦₆₄ g.o.2.tgenMark) ∗
    ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_FLUSH_N) ↦₆₄ g.o.2.flushN) ∗
      ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_ENV_SCAN) ↦₆₄ g.o.2.envScan)

private theorem vtcm_eq (M : LMap) (S B : BitVec 64) (σ : St L2) (g : DG (theOuterCM F11 Front Mc Ln)) :
    VTCM F11 Front Mc Ln M S B σ g =
      (⌜F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front Mc Ln) M S B σ g⌝ ∗
        (⌜CapPureM Mc Ln σ g.o.2⌝ ∗ restCM F11 Front Mc Ln M S B σ g)) :=
  rfl

set_option maxRecDepth 4096 in
/-- **The view, regrouped**: its two pure parts, the eight words, the rest. -/
private theorem v_allCM (M : LMap) (S B : BitVec 64) (σ : St L2) (g : DG (theOuterCM F11 Front Mc Ln)) :
    F2.Prove.F9.IfaceWholeM.VW (theOuterCM F11 Front Mc Ln) M S B σ g =
      (⌜F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front Mc Ln) M S B σ g⌝ ∗
        (⌜CapPureM Mc Ln σ g.o.2⌝ ∗ (eightCM F11 Front Mc Ln S σ g ∗ restCM F11 Front Mc Ln M S B σ g))) := by
  simp only [F2.Prove.F9.IfaceWholeM.VW, F2.Prove.F9.IfaceWholeM.VRW,
    F2.Prove.F9.IfaceWholeM.RestW, ConLecheX86.Prove.Store.StoreCells2, theOuterCM_cells, capWords,
    eightCM, restCM, reads, inWords, cellsAt, twCM, nb, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    ConLecheX86.Model.Layout.S_ARENA_TOP, ConLecheX86.Model.Layout.S_ARENA_LIMIT,
    ConLecheX86.Model.Layout.S_PROMO_TOP, ConLecheX86.Model.Layout.S_PROMO_LIMIT,
    ConLecheX86.Model.Layout.S_SCR_BASE, ConLecheX86.Model.Layout.S_SCR_MARK,
    ConLecheX86.Model.Layout.S_SMALL, ConLecheX86.Model.Layout.S_ARENA_END,
    ConLecheX86.F2.Flush.Tiers.R0CAP16.S_SMALL, ConLecheX86.F2.Flush.Tiers.R0CAP16.S_ARENA_END,
    ConLecheX86.F2.Flush.Tiers.R0CAP16.S_ARENA_LIMIT_APP, ↓reduceIte,
    SepProp.sepConj_emp]
  ac_rfl

/-- **`v_tier`**: the view is the two read words, the six written ones and the rest. -/
theorem v_tierCM (M : LMap) (S B : BitVec 64) (σ : St L2) (g : DG (theOuterCM F11 Front Mc Ln)) :
    F2.Prove.F9.IfaceWholeM.VW (theOuterCM F11 Front Mc Ln) M S B σ g =
      ((reads S (twCM F11 Front Mc Ln σ g) ∗ cellsAt S (inWords (twCM F11 Front Mc Ln σ g))) ∗ VTCM F11 Front Mc Ln M S B σ g) := by
  rw [v_allCM, vtcm_eq]
  show _ = (eightCM F11 Front Mc Ln S σ g ∗ _)
  ac_rfl

/-- **`t_args`**: the view gives `capTiersC`'s args. -/
theorem t_argsCM (M : LMap) (S B : BitVec 64) (σ : St L2) (g : DG (theOuterCM F11 Front Mc Ln)) :
    F2.Prove.F9.IfaceWholeM.VW (theOuterCM F11 Front Mc Ln) M S B σ g ⊢
      ⌜(twCM F11 Front Mc Ln σ g).small < 2 ^ 64 ∧ (twCM F11 Front Mc Ln σ g).P ≤ (twCM F11 Front Mc Ln σ g).A ∧
        (twCM F11 Front Mc Ln σ g).A ≤ ConLecheX86.Model.Layout.C_ARENA_WORDS⌝ ∗
      F2.Prove.F9.IfaceWholeM.VW (theOuterCM F11 Front Mc Ln) M S B σ g := by
  rw [v_allCM]
  refine pure_elim (fun hW => pure_elim (fun hC => ?_))
  have hso := hW.1.1
  have hP : g.w.img.top ≤ g.o.2.arenaEnd.toNat := by
    rw [hso.top]; exact Nat.le_trans hso.wf.top_le hC.1.1
  exact Entails.pure_right ⟨g.o.2.small.isLt, hP, hC.1.2⟩
    (Entails.pure_right hW (Entails.pure_right hC (Entails.refl _)))

end

end ConLecheX86.F2.Prove.F9.ClCheckCap
