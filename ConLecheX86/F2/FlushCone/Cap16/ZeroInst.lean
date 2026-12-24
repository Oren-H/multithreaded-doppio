import ConLecheX86.F2.FlushCone.Cap16.FlushZeroLaws
import ConLecheX86.F2.FlushCone.Cap16.PartZeroJoin

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells)
open ConLecheX86.Prove.F9.Decl (Iface Cells AccD)
open ConLecheX86.Prove.F9.Flush (FlushI)
open ConLecheX86.Cap16.BvarSweep (BvarView)
open ConLecheX86.Prove.Cap16.ZeroSide (ZsArgs ZsCells ZsArgsOK ZsArgsAcc WalkOut)

namespace ConLecheX86.F2.Prove.Cap16.StepZero

open ConLecheX86.Prove.Cap16
open ConLecheX86.F2.Prove.Cap16.Part119 (PromoData ghost frame PostCells PV)
open ConLecheX86.F2.Prove.Cap16.PartZero (M3W M3Pure M3Cells ZsPost ZeroLaws)
open ConLecheX86.F2.Prove.Cap16.ZeroJoin (arena_join)
open ConLecheX86.F2.Flush.Promote (PromoArgs2 ScratchCells2)
open ConLecheX86.F2.Flush.Rehash (RehashView2)

variable [XHost] {I : Iface} {F : FlushI I} {W : BvarView I} {RV : RehashView2 I F W} {D : PromoData I}
  {promote zero : I.P.St → I.G → I.P.St → I.G → Prop}

/-! ## The three words that stand in both `ZsCells` and `PostCells` -/

open ConLecheX86.Prove.Cap16.ZeroSide in
/-- The seven written words less `S_ARENA_TOP` and `S_ARENA_LIMIT`. -/
def wrRest (x : ZsArgs) (S : BitVec 64) : SepProp :=
  ((S + oXrecTop) ↦₆₄ x.xrecTop) ∗ ((S + oXmapCount) ↦₆₄ x.xmapCount) ∗
    ((S + oPnN) ↦₆₄ x.pnN) ∗ ((S + oPnNext) ↦₆₄ x.pnNext) ∗ ((S + oFlushN) ↦₆₄ x.flushN)

open ConLecheX86.Prove.Cap16.ZeroSide in
/-- The fifteen read words less `S_SCR_BASE`. -/
def roRest (x : ZsArgs) (S : BitVec 64) : SepProp :=
  ((S + oXmapBase) ↦₆₄ x.xmap.p) ∗ ((S + oXrecBase) ↦₆₄ x.xrec.p) ∗
    ((S + oPairBase) ↦₆₄ x.pair.p) ∗ ((S + oRuletBase) ↦₆₄ x.rulet.p) ∗
    ((S + oLeqvBase) ↦₆₄ x.leqv.p) ∗ ((S + oInstBase) ↦₆₄ x.inst.p) ∗
    ((S + oXmapMask) ↦₆₄ x.xmapMask) ∗ ((S + oXrecLimit) ↦₆₄ x.xrecLimit) ∗
    ((S + oPairMask) ↦₆₄ x.pairMask) ∗ ((S + oRuletMask) ↦₆₄ x.ruletMask) ∗
    ((S + oLeqvMask) ↦₆₄ x.leqvMask) ∗ ((S + oInstMask) ↦₆₄ x.instMask) ∗
    ((S + oWalkBase) ↦₆₄ x.wbase) ∗ ((S + oArenaEnd) ↦₆₄ x.arenaEnd)

open ConLecheX86.Prove.Cap16.ZeroSide in
/-- **`ZsCells` less the three words the promotion's post holds.** -/
def ZsRest (x : ZsArgs) (S : BitVec 64) : SepProp :=
  (x.xmap.cells ∗ x.xrec.cells ∗ x.pair.cells ∗ x.rulet.cells ∗ x.leqv.cells ∗ x.inst.cells) ∗
    (x.wbase ↦₆₄* x.warea) ∗ ((S + oWalkGen) ↦₃₂ x.gen) ∗ wrRest x S ∗ roRest x S

open ConLecheX86.Prove.Cap16.ZeroSide in
/-- **The zero side's cells are that rest and the three words.** An equality of assertions: the same cells in
two groupings. -/
theorem zs_cells_split (x : ZsArgs) (S : BitVec 64) :
    ZsCells x S = ZsRest x S ∗
      (((S + 72#64) ↦₆₄ x.arenaTop) ∗ ((S + 80#64) ↦₆₄ x.arenaLimit) ∗
        ((S + 2048#64) ↦₆₄ x.scrBase)) := by
  simp only [ZsCells, ZsRest, ZsArgs.wrWords, ZsArgs.roWords, wrRest, roRest, oArenaTop, oArenaLimit,
    oScrBase]
  ac_rfl

open ConLecheX86.Prove.Cap16.ZeroSide in
/-- **The walk words' two cases** (`WalkOut`'s pure part): either the generation word went up by one and the
area is untouched, or it wrapped, the generation is 1 and the area's stamps were cleared. -/
def WalkCond (z : ZsArgs) (gw : BitVec 32) (aw : List (BitVec 64)) : Prop :=
  (z.gen + 1#32 ≠ 0#32 ∧ gw = z.gen + 1#32 ∧ aw = z.warea) ∨
    (z.gen + 1#32 = 0#32 ∧ gw = 1#32 ∧ aw = ConLecheX86.Prove.Walk.clearStamps z.warea)

open ConLecheX86.Prove.Cap16.ZeroSide in
/-- **The cells after the zero step**, in the grouping the post law hands over: ONE arena (the promoted words
and the scratch words joined, which is the whole arena the state's image has at the limit `S_ARENA_END`), the
walk area and generation as `WalkOut` left them, the six areas zeroed, the seven written words at their new
values, the fifteen read words, and everything the part did not touch. -/
def AfterCells (S B : BitVec 64) (d : DeclImg) (x : PromoArgs2 PV) (img' : StoreImg2) (vi' : StoreTImg)
    (e' : EnvImg) (st2 : Store) (sus : List (BitVec 32)) (z : ZsArgs) (gw : BitVec 32) (aw : List (BitVec 64))
    (rest : SepProp) : SepProp :=
  ⌜WalkCond z gw aw⌝ ∗
  X86WP.Heap.pointsToWords32 B (img'.us ++ sus) ∗
    (z.wbase ↦₆₄* aw) ∗ ((S + oWalkGen) ↦₃₂ gw) ∗
    (z.xmap.zeroed ∗ z.xrec.zeroed ∗ z.pair.zeroed ∗ z.rulet.zeroed ∗ z.leqv.zeroed ∗ z.inst.zeroed) ∗
    z.wrWords' S ∗ z.roWords S ∗
    (HotCellsApp2 S img'.tapp ∗
      HotCellsLam2 S img'.tlam ∗
      HotCellsPi2 S img'.tpi) ∗
    PV.cells S vi' ∗ ConLecheX86.Prove.Store.LitCell S x.lr ∗
    ConLecheX86.Prove.Env.EnvCells S e' ∗ PromoTopCell S st2.top ∗
    ((S + BitVec.ofNat 64 O_PROMO_LIMIT) ↦₆₄ BitVec.ofNat 64 x.pl) ∗
    ScanCell S e' e'.et ∗ ConLecheX86.Prove.F7.LimitCell S x.lim ∗
    DeclCells S d ∗ rest

/-- **The arena limit's second word** `S_ARENA_LIMIT_APP` (`S + 88`): `StoreCells2`'s cell at the image's limit
less three. -/
def AppCell (S : BitVec 64) (img' : StoreImg2) : SepProp :=
  (S + 88#64) ↦₆₄ BitVec.ofNat 64 (img'.limit - 3)

/-! ## The ghost and the frame -/

/-- The frame of the zero part: everything of `M3`'s cells that `zsC` does not name -- the promotion's post
cells (the arena, the tables, the literal and environment words, the cap words and the scratch words), the
declaration cells, the bvar cells, and the remainder of the rest. -/
def PostRest (S B : BitVec 64) (x : PromoArgs2 PV) (img' : StoreImg2) (vi' : StoreTImg) (e' : EnvImg)
    (st2 : Store) (sus : List (BitVec 32)) : SepProp :=
  (X86WP.Heap.pointsToWords32 B img'.us ∗
      HotCellsApp2 S img'.tapp ∗
      HotCellsLam2 S img'.tlam ∗
      HotCellsPi2 S img'.tpi) ∗
    PV.cells S vi' ∗ ConLecheX86.Prove.Store.LitCell S x.lr ∗
      ConLecheX86.Prove.Env.EnvCells S e' ∗ PromoTopCell S st2.top ∗
      ((S + BitVec.ofNat 64 O_PROMO_LIMIT) ↦₆₄ BitVec.ofNat 64 x.pl) ∗
      ScanCell S e' e'.et ∗ ConLecheX86.Prove.F7.LimitCell S x.lim ∗
      ScratchCells2 B x.pl sus

/-- **The promotion's post cells are that rest, the arena limit's second word and the three words**
`S_ARENA_TOP`, `S_ARENA_LIMIT` and `S_SCR_BASE`, which `cap_zero_side` reads and writes. An equality of
assertions. -/
theorem post_cells_split (S B : BitVec 64) (x : PromoArgs2 PV) (img' : StoreImg2) (vi' : StoreTImg)
    (e' : EnvImg) (st2 : Store) (sus : List (BitVec 32)) :
    PostCells S B x img' vi' e' st2 sus = (PostRest S B x img' vi' e' st2 sus ∗ AppCell S img') ∗
      (((S + 72#64) ↦₆₄ BitVec.ofNat 64 img'.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img'.limit) ∗
        ((S + 2048#64) ↦₆₄ BitVec.ofNat 64 x.sb)) := by
  simp only [PostCells, PostRest, AppCell, StoreCells2, ZoneCells, O_PROMO_LIMIT, O_SCR_BASE]
  ac_rfl

end ConLecheX86.F2.Prove.Cap16.StepZero
