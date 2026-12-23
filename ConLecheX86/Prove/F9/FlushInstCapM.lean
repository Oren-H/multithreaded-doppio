import ConLecheX86.Prove.F9.FlushInstW
import ConLecheX86.Prove.F9.ClCheckCapSmall
import ConLecheX86.Prove.F9.FlushInstBnd
import ConLecheX86.Compose.OuterCap

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws)
open ConLecheX86.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Compose.OuterCap (theOuterCM theOuterCM_cells theOuterCM_grows capCells)
open ConLecheX86.Model.Layout (S_SCR_BASE S_SCR_MARK S_TAPP_MARK S_TLAM_MARK S_TPI_MARK S_TGEN_MARK S_FLUSH_N
  S_PROMO_TOP S_PROMO_LIMIT S_SMALL S_ARENA_END S_ENV_SCAN S_INST_MASK S_INST_BASE)

namespace ConLecheX86.Prove.F9.FlushInst

section
variable [X86WP.XHost] (F11 Front : Outer) (M : LMap) (Lw : Nat)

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
  rest S B σ o := (ConLecheX86.Compose.OuterAll.C16.theOuter F11 Front).cells S B σ o.1 ∗
    ⌜ConLecheX86.Compose.OuterCap.CapPureM M Lw σ o.2⌝ ∗ ((S + 2048#64) ↦₆₄ o.2.scrBase) ∗
    ((S + 2096#64) ↦₆₄ o.2.flushN) ∗ ((S + 2104#64) ↦₆₄ o.2.promoTop) ∗
    ((S + 2112#64) ↦₆₄ o.2.promoLimit) ∗ ((S + 2192#64) ↦₆₄ o.2.arenaEnd) ∗
    ((S + 1272#64) ↦₆₄ o.2.envScan) ∗
    ((S + 640#64) ↦₆₄ o.2.instMask) ∗
    ((S + 920#64) ↦₆₄ o.2.instBase) ∗ ConLecheX86.Compose.OuterCap.instCells o.2
  cells_eq S B σ o := by
    rw [theOuterCM_cells]
    simp only [capCells, S_SCR_BASE, S_SCR_MARK, S_TAPP_MARK, S_TLAM_MARK, S_TPI_MARK, S_TGEN_MARK, S_FLUSH_N,
      S_PROMO_TOP, S_PROMO_LIMIT, S_SMALL, S_ARENA_END, S_ENV_SCAN,
      S_INST_MASK, S_INST_BASE]
    ac_rfl
  small_grows _ _ _ _ h := by rw [(theOuterCM_grows.mp h).2]

end

section
variable [X86WP.XHost] (M : LMap) (F11 Front : Outer) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLaws rd room cap preB)

/-- **THE FLUSH INTERFACE AT THE PER-MAP WHOLE VIEW WITH THE TIED CAP OUTER PART**: only the flush relation is
left as a parameter. -/
def flushWCM (Fl : St → DG (theOuterCM F11 Front M Lw) → St → DG (theOuterCM F11 Front M Lw) → Prop)
    (hFl : ∀ σ g σ' g', Fl σ g σ' g' → FlStoreW (capViewCM F11 Front M Lw) σ g σ' g') :
    ConLecheX86.Prove.F9.Flush.FlushI
      (ConLecheX86.Prove.F9.IfaceWholeM.ifaceWhole M (theOuterCM F11 Front M Lw) L) :=
  flushW M (theOuterCM F11 Front M Lw) L (capViewCM F11 Front M Lw)
    (bndSplitW M (theOuterCM F11 Front M Lw) L (capCellsCM F11 Front M Lw)) Fl hFl

end

end ConLecheX86.Prove.F9.FlushInst
