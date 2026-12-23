import ConLecheX86.F2.FlushCone.Cap16.PromoteLawCM
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeMR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open ConLecheX86.Model X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.View (wT)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St St.rs fvW Outer DG topW IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.Prove.F9.IfaceWhole (EnvCellsR)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM CapPureM)
open ConLecheX86.F2.Compose.OuterCap (capWords)
open ConLecheX86.Cap16.BvarSweep (BvarView)
open ConLecheX86.Model.Layout (S_SCR_BASE S_SCR_MARK S_TAPP_MARK S_TLAM_MARK S_TPI_MARK S_TGEN_MARK S_FLUSH_N
  S_PROMO_TOP S_PROMO_LIMIT S_SMALL S_ARENA_END S_ENV_SCAN S_PAIR_MASK)

set_option maxRecDepth 8000

namespace ConLecheX86.F2.Prove.Cap16.BvarCM

open ConLecheX86.F2.Prove.Cap16.PartStep (ICM)

section

variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : IfaceWholeLawsR L2 rd room cap preB)

/-- **The cap words other than `S_SCR_BASE`**, in `capWords`' own order. `capWords` is right-nested with
the scratch-base word first, so `capWords S g = ((S + S_SCR_BASE) ↦₆₄ g.scrBase) ∗ capRest S g` by `rfl`
(`capWords_split` below). -/
def capRest (S : BitVec 64) (g : ConLecheX86.Compose.OuterCap.CapG) : SepProp :=
  ((S + BitVec.ofNat 64 S_SCR_MARK) ↦₆₄ g.scrMark) ∗
    ((S + BitVec.ofNat 64 S_TAPP_MARK) ↦₆₄ g.tappMark) ∗
    ((S + BitVec.ofNat 64 S_TLAM_MARK) ↦₆₄ g.tlamMark) ∗
    ((S + BitVec.ofNat 64 S_TPI_MARK) ↦₆₄ g.tpiMark) ∗
    ((S + BitVec.ofNat 64 S_TGEN_MARK) ↦₆₄ g.tgenMark) ∗
    ((S + BitVec.ofNat 64 S_FLUSH_N) ↦₆₄ g.flushN) ∗
    ((S + BitVec.ofNat 64 S_PROMO_TOP) ↦₆₄ g.promoTop) ∗
    ((S + BitVec.ofNat 64 S_PROMO_LIMIT) ↦₆₄ g.promoLimit) ∗
    ((S + BitVec.ofNat 64 S_SMALL) ↦₆₄ g.small) ∗
    ((S + BitVec.ofNat 64 S_ARENA_END) ↦₆₄ g.arenaEnd) ∗
    ((S + BitVec.ofNat 64 S_ENV_SCAN) ↦₆₄ g.envScan)

/-- **The rest of `ICM`'s view**: everything but the bvar table and the `S_SCR_BASE` word. The order is the
view's own, read outwards: the ENV_TOP word, the store cells, the generation table (the other half of
`wT.cells`), the env cells, the handle words, the kept cells, the knot words, the three outer parts, the cap
pure fact, the other cap words, and the view's pure part. -/
def vrCM (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw)) : SepProp :=
  ((S + 1256#64) ↦₆₄ topW (theOuterCM F11 Front M Lw) S B g) ∗
    StoreCells2 B S g.w.img ∗
    GenCells S g.w.tv.gen ∗
    EnvCellsR S g.w.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs ∗
    ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B g.w.kept ∗
    ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗
    (ConLecheX86.F2.Compose.OuterAll.C16.theOuter F11 Front).cells S B s g.o.1 ∗
    ⌜CapPureM M Lw s g.o.2⌝ ∗
    capRest S g.o.2 ∗
    ⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Lw) M S B s g⌝

/-- **The view splits into the table, the scratch-base word and the rest** -- `BvarView.v_bvar` at this
instance. Both factors are genuinely inside the view: the table through `wT.cells` and the word through the
outer part's `capWords`, so this is an unfolding and a rearrangement. -/
theorem v_bvar_CM (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw)) :
    (ICM M F11 Front Lw L).V S B s g =
      (BvarCells S g.w.tv.bv ∗ ((S + 2048#64) ↦₆₄ g.o.2.scrBase) ∗ vrCM M F11 Front Lw S B s g) := by
  simp only [ICM, ConLecheX86.F2.Prove.F9.IfaceWholeM.ifaceWholeR, ConLecheX86.F2.Prove.F9.IfaceWholeM.VW,
    ConLecheX86.F2.Prove.F9.IfaceWholeM.VRW, ConLecheX86.F2.Prove.F9.IfaceWholeM.RestW,
    ConLecheX86.F2.Compose.OuterCap.theOuterCM_cells, ConLecheX86.F2.Prove.View.wT, storeT2_cells, vrCM, capWords,
    capRest, S_SCR_BASE, ConLecheX86.F2.Model.Layout.S_SCR_BASE]
  ac_rfl

theorem ok_CM (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw))
    (hinv : (ICM M F11 Front Lw L).Inv s g) :
    BvarOK s.core.store g.w.tv.bv :=
  hinv.1.2.1.1

/-- **The bvar view at `theFlushCM`'s instance.** -/
def bvarViewCM : BvarView (ICM M F11 Front Lw L) where
  store s := s.core.store
  bv _ _ _ g := g.w.tv.bv
  scr _ _ _ g := g.o.2.scrBase
  VR S B s g := vrCM M F11 Front Lw S B s g
  v_bvar := v_bvar_CM M F11 Front Lw L
  ok := ok_CM M F11 Front Lw L

end

end ConLecheX86.F2.Prove.Cap16.BvarCM
