import ConLecheX86.F2.FlushCone.Cap16.PromoteBvarCM
import ConLecheX86.F2.Flush.RehashStmt
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open ConLecheX86.Model X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG topW IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.Prove.F9.IfaceWhole (EnvCellsR)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM CapPureM)
open ConLecheX86.Model.Layout (S_SCR_BASE S_SCR_MARK S_TAPP_MARK S_TLAM_MARK S_TPI_MARK S_TGEN_MARK S_FLUSH_N
  S_PROMO_TOP S_PROMO_LIMIT S_SMALL S_ARENA_END S_ENV_SCAN)
open ConLecheX86.Prove.Cap16 (PromoTopCell)

set_option maxRecDepth 8000

namespace ConLecheX86.F2.Prove.Cap16.ViewCM

open ConLecheX86.F2.Prove.Cap16.BvarCM (vrCM capRest bvarViewCM)

section
variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : IfaceWholeLawsR L2 rd room cap preB)

/-- **The rest of the view that `cap_rehash` does not touch**: `vrCM` without the store cells, T_GEN's cells and
the `S_PROMO_TOP` word, with `capRest`'s ten other words written out in its own order. -/
def vtCM (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw)) : SepProp :=
  ((S + 1256#64) ↦₆₄ topW (theOuterCM F11 Front M Lw) S B g) ∗
    EnvCellsR S g.w.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs ∗
    ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B g.w.kept ∗
    ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗
    (ConLecheX86.F2.Compose.OuterAll.C16.theOuter F11 Front).cells S B s g.o.1 ∗
    ⌜CapPureM M Lw s g.o.2⌝ ∗
    ((S + BitVec.ofNat 64 S_SCR_MARK) ↦₆₄ g.o.2.scrMark) ∗
    ((S + BitVec.ofNat 64 S_TAPP_MARK) ↦₆₄ g.o.2.tappMark) ∗
    ((S + BitVec.ofNat 64 S_TLAM_MARK) ↦₆₄ g.o.2.tlamMark) ∗
    ((S + BitVec.ofNat 64 S_TPI_MARK) ↦₆₄ g.o.2.tpiMark) ∗
    ((S + BitVec.ofNat 64 S_TGEN_MARK) ↦₆₄ g.o.2.tgenMark) ∗
    ((S + BitVec.ofNat 64 S_FLUSH_N) ↦₆₄ g.o.2.flushN) ∗
    ((S + BitVec.ofNat 64 S_PROMO_LIMIT) ↦₆₄ g.o.2.promoLimit) ∗
    ((S + BitVec.ofNat 64 S_SMALL) ↦₆₄ g.o.2.small) ∗
    ((S + BitVec.ofNat 64 S_ARENA_END) ↦₆₄ g.o.2.arenaEnd) ∗
    ((S + BitVec.ofNat 64 S_ENV_SCAN) ↦₆₄ g.o.2.envScan) ∗
    ⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Lw) M S B s g⌝

/-- **The promotion-top cell of the view IS `PromoTopCell` at its number**: the word is a `BitVec`, the cell takes a
`Nat`, and `BitVec.ofNat 64 w.toNat = w` for a 64-bit `w`. -/
theorem promoTop_cell (S : BitVec 64) (g : DG (theOuterCM F11 Front M Lw)) :
    PromoTopCell S g.o.2.promoTop.toNat = ((S + BitVec.ofNat 64 S_PROMO_TOP) ↦₆₄ g.o.2.promoTop) := by
  unfold PromoTopCell
  have hb : BitVec.ofNat 64 g.o.2.promoTop.toNat = g.o.2.promoTop :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt g.o.2.promoTop.isLt])
  rw [hb]
  simp only [S_PROMO_TOP]

/-- **The rest of the bvar view splits into the store cells, T_GEN's cells, the promotion-top word and `vtCM`**:
`rvCM`'s `v_tab` at `VT := vtCM`. An unfolding and a rearrangement. -/
theorem v_tab_CM (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw)) :
    (bvarViewCM M F11 Front Lw L).VR S B s g =
      (StoreCells2 B S g.w.img ∗ GenCells S g.w.tv.gen ∗ PromoTopCell S g.o.2.promoTop.toNat ∗
        vtCM M F11 Front Lw S B s g) := by
  rw [promoTop_cell]
  show vrCM M F11 Front Lw S B s g = _
  simp only [vrCM, vtCM, capRest]
  ac_rfl

end

end ConLecheX86.F2.Prove.Cap16.ViewCM
