import ConLecheX86.Hand.Flush.ZeroSideX2
import ConLecheX86.F2.FlushCone.Cap16.ZeroInst
import ConLecheX86.F2.Flush.ZeroSideDefs
import ConLecheX86.Hand.Flush.ZeroSideE7Defs
import ConLecheX86.Hand.Flush.ZeroSideLXDefs
import ConLecheX86.Hand.Flush.ZeroSideLX8Defs
import ConLecheX86.Hand.Flush.ZeroSidePWDefs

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
open ConLecheX86.Prove.Cap16.ZeroSide (ZsArgs ZsCells ZsArgsOK ZsArgsAcc WalkOut ZsArgsJ ZsCellsJ ZsArgsOKJ
  ZsArgsAccJ)

namespace ConLecheX86.F2.Prove.Cap16.StepZero

open ConLecheX86.Prove.Cap16
open ConLecheX86.F2.Prove.Cap16.Part119 (PromoData ghost frame PostCells PV)
open ConLecheX86.F2.Prove.Cap16.PartZero (M3W M3Pure M3Cells ZsPost ZeroLaws)
open ConLecheX86.F2.Prove.Cap16.ZeroJoin (arena_join)
open ConLecheX86.F2.Flush.Promote (PromoArgs2 ScratchCells2)
open ConLecheX86.F2.Flush.Rehash (RehashView2)

variable [XHost] {I : Iface} {F : FlushI I} {W : BvarView I} {RV : RehashView2 I F W} {D : PromoData I}
  {promote zero : I.P.St → I.G → I.P.St → I.G → Prop}

/-! ## The split at the joined contract -/

/-- **`ZsCellsJ` less the three words the promotion's post holds**: the two added areas and their three words
in front, then `ZsRest`. -/
abbrev ZsRestJ (x : ZsArgsJ) (S : BitVec 64) : SepProp :=
  (x.t15.cells ∗ x.lbv.cells ∗ x.roWordsJ S) ∗ ZsRest x.toZsArgs S

/-- **The joined contract's cells are that rest and the three routed words.** The added factors go through
unchanged; the content is `zs_cells_split`. -/
theorem zs_cells_splitJ (x : ZsArgsJ) (S : BitVec 64) :
    ZsCellsJ x S = ZsRestJ x S ∗
      (((S + 72#64) ↦₆₄ x.arenaTop) ∗ ((S + 80#64) ↦₆₄ x.arenaLimit) ∗
        ((S + 2048#64) ↦₆₄ x.scrBase)) := by
  simp only [ZsRestJ]
  show (x.t15.cells ∗ x.lbv.cells ∗ x.roWordsJ S) ∗ ZsCells x.toZsArgs S = _
  rw [zs_cells_split x.toZsArgs S]
  ac_rfl

/-! ## The cells after the step, at the joined contract -/

open ConLecheX86.Prove.Cap16.ZeroSide in
def AfterCellsJ (S B : BitVec 64) (d : DeclImg) (x : PromoArgs2 PV) (img' : StoreImg2) (vi' : StoreTImg)
    (e' : EnvImg) (st2 : Store) (sus : List (BitVec 32)) (z : ZsArgsJ) (gw : BitVec 32) (aw : List (BitVec 64))
    (rest : SepProp) : SepProp :=
  (z.t15.zeroed ∗ z.lbv.zeroed ∗ z.roWordsJ S) ∗
    AfterCells S B d x img' vi' e' st2 sus z.toZsArgs gw aw rest

/-! ## What the per-map instantiation supplies at the joined contract -/

/-! ## The frame and the four laws -/

open ConLecheX86.F2.Flush.ZeroSide (ZsArgsF2 ZsCellsF2 ZsArgsOKF2 ZsArgsAccF2)
open ConLecheX86.Hand.Flush.ZeroSideE7 (ZsArgsE7 ZsCellsE7 ZsArgsOKE7 ZsArgsAccE7 oLpudN oLpuTbl)

/-- **`ZsCellsF2` less the three words the promotion's post holds**: the two side tables and their six words in
front, then `ZsRestJ`. -/
abbrev ZsRestF2 (x : ZsArgsF2) (S : BitVec 64) : SepProp :=
  (x.t2m.cells ∗ x.t1m.cells ∗ x.roWordsF2 S ∗ x.wrWordsF2 S) ∗ ZsRestJ x.toZsArgsJ S

theorem zs_cells_splitF2 (x : ZsArgsF2) (S : BitVec 64) :
    ZsCellsF2 x S = ZsRestF2 x S ∗
      (((S + 72#64) ↦₆₄ x.arenaTop) ∗ ((S + 80#64) ↦₆₄ x.arenaLimit) ∗
        ((S + 2048#64) ↦₆₄ x.scrBase)) := by
  simp only [ZsRestF2, ZsCellsF2]
  rw [zs_cells_splitJ x.toZsArgsJ S]
  ac_rfl

def AfterCellsF2 (S B : BitVec 64) (d : DeclImg) (x : PromoArgs2 PV) (img' : StoreImg2) (vi' : StoreTImg)
    (e' : EnvImg) (st2 : Store) (sus : List (BitVec 32)) (z : ZsArgsF2) (gw : BitVec 32) (aw : List (BitVec 64))
    (rest : SepProp) : SepProp :=
  (z.t2m.zeroed ∗ z.t1m.zeroed ∗ z.roWordsF2 S ∗ z.wrWordsF2' S) ∗
    AfterCellsJ S B d x img' vi' e' st2 sus z.toZsArgsJ gw aw rest

/-- **`ZsCellsE7` less the three words the promotion's post holds**: the table's words and the count word in
front, then `ZsRestF2`. -/
abbrev ZsRestE7 (x : ZsArgsE7) (S : BitVec 64) : SepProp :=
  (((S + oLpuTbl) ↦₆₄* x.lpuWs) ∗ ((S + oLpudN) ↦₆₄ x.lpuCount)) ∗ ZsRestF2 x.toZsArgsF2 S

/-- **The contract's cells are that rest and the three routed words.** The two added factors go through
unchanged; the content is `zs_cells_splitF2`. -/
theorem zs_cells_splitE7 (x : ZsArgsE7) (S : BitVec 64) :
    ZsCellsE7 x S = ZsRestE7 x S ∗
      (((S + 72#64) ↦₆₄ x.arenaTop) ∗ ((S + 80#64) ↦₆₄ x.arenaLimit) ∗
        ((S + 2048#64) ↦₆₄ x.scrBase)) := by
  simp only [ZsRestE7, ZsCellsE7]
  rw [zs_cells_splitF2 x.toZsArgsF2 S]
  ac_rfl

/-- **The cells after the zero step**: the table zeroed and the count word 0, then `AfterCellsF2`. -/
def AfterCellsE7 (S B : BitVec 64) (d : DeclImg) (x : PromoArgs2 PV) (img' : StoreImg2) (vi' : StoreTImg)
    (e' : EnvImg) (st2 : Store) (sus : List (BitVec 32)) (z : ZsArgsE7) (gw : BitVec 32) (aw : List (BitVec 64))
    (rest : SepProp) : SepProp :=
  ((z.lpu S).zeroed ∗ ((S + oLpudN) ↦₆₄ 0#64)) ∗
    AfterCellsF2 S B d x img' vi' e' st2 sus z.toZsArgsF2 gw aw rest

/-! ## The level memo's area (item (ZL)): two more factors in front -/

open ConLecheX86.Hand.Flush.ZeroSideLX (ZsArgsLX ZsCellsLX ZsArgsOKLX ZsArgsAccLX)

/-- **`ZsCellsLX` less the three words the promotion's post holds**: the base word and the area's words in
front, then `ZsRestE7`. -/
abbrev ZsRestLX (x : ZsArgsLX) (S : BitVec 64) : SepProp :=
  (((S + ConLecheX86.Hand.Flush.ZeroSideLX.oLxBase) ↦₆₄ x.lxP) ∗ (x.lxP ↦₆₄* x.lxWs)) ∗
    ZsRestE7 x.toZsArgsE7 S

/-- **The contract's cells are that rest and the three routed words.** The two added factors go through
unchanged; the content is `zs_cells_splitE7`. -/
theorem zs_cells_splitLX (x : ZsArgsLX) (S : BitVec 64) :
    ZsCellsLX x S = ZsRestLX x S ∗
      (((S + 72#64) ↦₆₄ x.arenaTop) ∗ ((S + 80#64) ↦₆₄ x.arenaLimit) ∗
        ((S + 2048#64) ↦₆₄ x.scrBase)) := by
  simp only [ZsRestLX, ZsCellsLX]
  rw [zs_cells_splitE7 x.toZsArgsE7 S]
  ac_rfl

/-- **The cells after the zero step**: the base word and the area zeroed, then `AfterCellsE7`. -/
def AfterCellsLX (S B : BitVec 64) (d : DeclImg) (x : PromoArgs2 PV) (img' : StoreImg2) (vi' : StoreTImg)
    (e' : EnvImg) (st2 : Store) (sus : List (BitVec 32)) (z : ZsArgsLX) (gw : BitVec 32) (aw : List (BitVec 64))
    (rest : SepProp) : SepProp :=
  (((S + ConLecheX86.Hand.Flush.ZeroSideLX.oLxBase) ↦₆₄ z.lxP) ∗ z.lx.zeroed) ∗
    AfterCellsE7 S B d x img' vi' e' st2 sus z.toZsArgsE7 gw aw rest

open ConLecheX86.Hand.Flush.ZeroSideLX8 (ZsArgsLX8 ZsCellsLX8 ZsArgsOKLX8 ZsArgsAccLX8)

/-- **`ZsCellsLX8` less the arena limit's second word and the three words the promotion's post holds**: the side
table's words and the second count word, the two tables' words, then `ZsRestLX`. -/
abbrev ZsRestLX8 (x : ZsArgsLX8) (S : BitVec 64) : SepProp :=
  (((S + ConLecheX86.Hand.Flush.ZeroSideLX8.oLpu2Tbl) ↦₆₄* x.lpu2Ws) ∗
      ((S + ConLecheX86.Hand.Flush.ZeroSideLX8.oLpud2N) ↦₆₄ x.lpu2Count)) ∗
  ((((S + ConLecheX86.Hand.Flush.ZeroSideE8.oWsc) ↦₆₄* x.wscWs) ∗
      ((S + ConLecheX86.Hand.Flush.ZeroSideE8.oLlq) ↦₆₄* x.llqWs)) ∗
    ZsRestLX x.toZsArgsLX S)

/-- **The contract's cells are that rest, the arena limit's second word and the three routed words.** The two
added tables go through unchanged; `S_ARENA_LIMIT_APP`'s cell is routed like the three words, because the
promotion's post holds it too (`StoreCells2`, `AppCell`); the content is `zs_cells_splitLX`. -/
theorem zs_cells_splitLX8 (x : ZsArgsLX8) (S : BitVec 64) :
    ZsCellsLX8 x S = ZsRestLX8 x S ∗ ((S + 88#64) ↦₆₄ x.appOld) ∗
      (((S + 72#64) ↦₆₄ x.arenaTop) ∗ ((S + 80#64) ↦₆₄ x.arenaLimit) ∗
        ((S + 2048#64) ↦₆₄ x.scrBase)) := by
  simp only [ZsRestLX8, ZsCellsLX8, ConLecheX86.Hand.Flush.ZeroSideLX8.oArenaLimitApp]
  rw [zs_cells_splitLX x.toZsArgsLX S]
  ac_rfl

/-- **The cells after the zero step**: the side table zeroed and the second count word 0, the two tables zeroed and
`S_ARENA_LIMIT_APP` at the arena's end less three, then `AfterCellsLX`. -/
def AfterCellsLX8 (S B : BitVec 64) (d : DeclImg) (x : PromoArgs2 PV) (img' : StoreImg2) (vi' : StoreTImg)
    (e' : EnvImg) (st2 : Store) (sus : List (BitVec 32)) (z : ZsArgsLX8) (gw : BitVec 32) (aw : List (BitVec 64))
    (rest : SepProp) : SepProp :=
  ((z.lpu2 S).zeroed ∗ ((S + ConLecheX86.Hand.Flush.ZeroSideLX8.oLpud2N) ↦₆₄ 0#64)) ∗
  (((z.wsc S).zeroed ∗ (z.llq S).zeroed ∗
      ((S + ConLecheX86.Hand.Flush.ZeroSideLX8.oArenaLimitApp) ↦₆₄ (z.arenaEnd - 3#64))) ∗
    AfterCellsLX S B d x img' vi' e' st2 sus z.toZsArgsLX gw aw rest)

open ConLecheX86.Hand.Flush.ZeroSidePW (ZsArgsPW ZsCellsPW ZsArgsOKPW ZsArgsAccPW)

/-- **`ZsCellsPW` less the arena limit's second word and the three words the promotion's post holds**: PWM's base
word, its count word and its table's words, LONGV's words, FMASK's words, the open context's count, the states' table, the kept answers about recursors, the count and the account of the questions asked later, then `ZsRestLX8`. -/
abbrev ZsRestPW (x : ZsArgsPW) (S : BitVec 64) : SepProp :=
  (((S + ConLecheX86.Hand.Flush.ZeroSidePW.oPwmBase) ↦₆₄ x.pwmP) ∗
      ((S + ConLecheX86.Hand.Flush.ZeroSidePW.oPwmCount) ↦₆₄ x.pwmCount) ∗ (x.pwmP ↦₆₄* x.pwmWs) ∗
      ((S + ConLecheX86.Hand.Flush.ZeroSidePW.oLongv) ↦₆₄* x.longWs) ∗
      ((S + ConLecheX86.Hand.Flush.ZeroSidePW.oFmask) ↦₆₄* x.maskWs) ∗ ((S + ConLecheX86.Hand.Flush.ZeroSidePW.oCtxTop) ↦₆₄ x.ctxTop) ∗
      ((S + ConLecheX86.Hand.Flush.ZeroSidePW.oAskBase) ↦₆₄ x.askP) ∗ (x.askP ↦₆₄* x.askWs) ∗ ((S + ConLecheX86.Hand.Flush.ZeroSidePW.oRk) ↦₆₄* x.rkWs) ∗
      ((S + ConLecheX86.Hand.Flush.ZeroSidePW.oNq) ↦₆₄ x.nq) ∗ ((S + ConLecheX86.Hand.Flush.ZeroSidePW.oNqA) ↦₆₄ x.nqA)) ∗
    ZsRestLX8 x.toZsArgsLX8 S

/-- **The contract's cells are that rest, the arena limit's second word and the three routed words.** PWM's group
goes through unchanged; the content is `zs_cells_splitLX8`. -/
theorem zs_cells_splitPW (x : ZsArgsPW) (S : BitVec 64) :
    ZsCellsPW x S = ZsRestPW x S ∗ ((S + 88#64) ↦₆₄ x.appOld) ∗
      (((S + 72#64) ↦₆₄ x.arenaTop) ∗ ((S + 80#64) ↦₆₄ x.arenaLimit) ∗
        ((S + 2048#64) ↦₆₄ x.scrBase)) := by
  simp only [ZsRestPW, ZsCellsPW]
  rw [zs_cells_splitLX8 x.toZsArgsLX8 S]
  ac_rfl

/-- **The cells after the zero step**: PWM's base word, its count word 0 and its table zeroed, LONGV and FMASK zeroed, the open
context's count 0, then `AfterCellsLX8`. -/
def AfterCellsPW (S B : BitVec 64) (d : DeclImg) (x : PromoArgs2 PV) (img' : StoreImg2) (vi' : StoreTImg)
    (e' : EnvImg) (st2 : Store) (sus : List (BitVec 32)) (z : ZsArgsPW) (gw : BitVec 32) (aw : List (BitVec 64))
    (rest : SepProp) : SepProp :=
  (((S + ConLecheX86.Hand.Flush.ZeroSidePW.oPwmBase) ↦₆₄ z.pwmP) ∗
      ((S + ConLecheX86.Hand.Flush.ZeroSidePW.oPwmCount) ↦₆₄ 0#64) ∗ z.pwm.zeroed ∗ (z.tbl3 S).zeroed ∗ (z.mask S).zeroed ∗
      ((S + ConLecheX86.Hand.Flush.ZeroSidePW.oCtxTop) ↦₆₄ 0#64) ∗ ((S + ConLecheX86.Hand.Flush.ZeroSidePW.oAskBase) ↦₆₄ z.askP) ∗ z.ask.zeroed ∗ (z.rk S).zeroed ∗
      ((S + ConLecheX86.Hand.Flush.ZeroSidePW.oNq) ↦₆₄ 0#64) ∗ ((S + ConLecheX86.Hand.Flush.ZeroSidePW.oNqA) ↦₆₄ 0#64)) ∗
    AfterCellsLX8 S B d x img' vi' e' st2 sus z.toZsArgsLX8 gw aw rest

open ConLecheX86.Hand.Flush.ZeroSideX2 (ZsArgsX2 ZsCellsX2 ZsArgsAccX2 ZsArgsOKX2 X2Clear)

abbrev ZsRestX2 (x : ZsArgsX2) (S : BitVec 64) : SepProp := (ConLecheX86.F2.Prove.Kept.SecondX.X2Any S x.x2b ∗ ((S + 56098816#64) ↦₆₄* x.spWs)) ∗ ZsRestPW x.toZsArgsPW S

theorem zs_cells_splitX2 (x : ZsArgsX2) (S : BitVec 64) :
    ZsCellsX2 x S = ZsRestX2 x S ∗ ((S + 88#64) ↦₆₄ x.appOld) ∗
      (((S + 72#64) ↦₆₄ x.arenaTop) ∗ ((S + 80#64) ↦₆₄ x.arenaLimit) ∗
        ((S + 2048#64) ↦₆₄ x.scrBase)) := by
  simp only [ZsRestX2, ZsCellsX2]
  rw [zs_cells_splitPW x.toZsArgsPW S]
  ac_rfl

def AfterCellsX2 (S B : BitVec 64) (d : DeclImg) (x : PromoArgs2 PV) (img' : StoreImg2) (vi' : StoreTImg)
    (e' : EnvImg) (st2 : Store) (sus : List (BitVec 32)) (z : ZsArgsX2) (gw : BitVec 32) (aw : List (BitVec 64))
    (rest : SepProp) : SepProp :=
  X2Clear z S ∗ AfterCellsPW S B d x img' vi' e' st2 sus z.toZsArgsPW gw aw rest

structure ZeroCMF2 (I : Iface) (F : FlushI I) (W : BvarView I) (RV : RehashView2 I F W) (D : PromoData I)
    (promote zero : I.P.St → I.G → I.P.St → I.G → Prop) where
  /-- The zero side's ghost. -/
  zs : BitVec 64 → BitVec 64 → DeclImg → I.P.St → I.G → M3W I → ZsArgsX2
  rest : BitVec 64 → BitVec 64 → DeclImg → I.P.St → I.G → M3W I → SepProp
  v_vp : ∀ S B d s' g' (w : M3W I), D.VP S B w.s w.g ⊢
    (ZsRestX2 (zs S B d s' g' w) S ∗ rest S B d s' g' w)
  /-- The arena's top word at the entry of the zero part is the promoted image's top. -/
  tie_top : ∀ S B d s' g' (w : M3W I),
    (zs S B d s' g' w).arenaTop = BitVec.ofNat 64 w.img2.top
  /-- Its limit word is the promoted image's limit. -/
  tie_lim : ∀ S B d s' g' (w : M3W I),
    (zs S B d s' g' w).arenaLimit = BitVec.ofNat 64 w.img2.limit
  /-- Its scratch base is the bvar view's. -/
  tie_scr : ∀ S B d s' g' (w : M3W I),
    (zs S B d s' g' w).scrBase = BitVec.ofNat 64 (W.scr S B w.s w.g).toNat
  /-- Its `S_ARENA_LIMIT_APP` word is the promoted image's limit less three (`AppCell`). -/
  tie_app : ∀ S B d s' g' (w : M3W I),
    (zs S B d s' g' w).appOld = BitVec.ofNat 64 (w.img2.limit - 3)
  /-- The arguments of `zsCF2`, from the layout the flush's entry left and the stage's cells. -/
  args_of : ∀ S B d s' g' w (m : Mem 64) (Rf : SepProp), M3Pure F W RV D promote S B s' g' w →
    m ⊨ ConLecheX86.F2.Prove.Cap16.PartZero.M3Cells W RV D S B d w ∗ Rf → AccD I S B d →
      ZsArgsOKX2 (zs S B d s' g' w) S
  acc_of : ∀ S B d s' g' w (t : MachineData), M3Pure F W RV D promote S B s' g' w → AccD I S B d →
    t.regs.r14.toBitVec = S → ZsArgsAccX2 (zs S B d s' g' w) t.regs.r14.toBitVec
  /-- The state the stage is in after the zero step. -/
  sz : BitVec 64 → BitVec 64 → DeclImg → I.P.St → I.G → M3W I → I.P.St
  /-- Its layout, at the walk case the call took. -/
  gz : BitVec 64 → BitVec 64 → DeclImg → I.P.St → I.G → M3W I → BitVec 32 → List (BitVec 64) → I.G
  /-- **The pure step**, in either walk case. -/
  step_of : ∀ S B d s' g' w (gw : BitVec 32) (aw : List (BitVec 64)),
    M3Pure F W RV D promote S B s' g' w → zero s' g' (sz S B d s' g' w) (gz S B d s' g' w gw aw)
  /-- The stack floor is kept across the step. -/
  lo_of : ∀ S B d s' g' w (gw : BitVec 32) (aw : List (BitVec 64)) (lo : BitVec 64), I.LoOK g' lo →
    I.LoOK (gz S B d s' g' w gw aw) lo
  /-- **The promoted arena fills the zone** (in units), so the scratch units sit at its end. -/
  len_of : ∀ S B (d : DeclImg) s' g' (w : M3W I), M3Pure F W RV D promote S B s' g' w →
    w.img2.us.length = (ghost W RV D S B w.s w.g w.img' w.gg w.lo).pl
  v_after : ∀ S B d s' g' (w : M3W I) (gw : BitVec 32) (aw : List (BitVec 64)),
    M3Pure F W RV D promote S B s' g' w →
    AfterCellsX2 S B d (ghost W RV D S B w.s w.g w.img' w.gg w.lo) w.img2 w.vi2 w.e2 w.st2 w.sus
        (zs S B d s' g' w) gw aw (rest S B d s' g' w) ⊢
      Cells I S B d (sz S B d s' g' w) (gz S B d s' g' w gw aw)

def zfrF2 (Z : ZeroCMF2 I F W RV D promote zero) (S B : BitVec 64) (d : DeclImg) (s' : I.P.St) (g' : I.G)
    (w : M3W I) : SepProp :=
  PostRest S B (ghost W RV D S B w.s w.g w.img' w.gg w.lo) w.img2 w.vi2 w.e2 w.st2 w.sus ∗
    DeclCells S d ∗ Z.rest S B d s' g' w

theorem zsplitF2 (Z : ZeroCMF2 I F W RV D promote zero) (S B : BitVec 64) (d : DeclImg) (s' : I.P.St)
    (g' : I.G) (w : M3W I) :
    M3Cells W RV D S B d w ⊢ ZsCellsX2 (Z.zs S B d s' g' w) S ∗ zfrF2 Z S B d s' g' w := by
  refine Entails.trans (sepConj_mono_right (sepConj_mono_right (Z.v_vp S B d s' g' w))) ?_
  simp only [zfrF2, zs_cells_splitX2, post_cells_split, AppCell,
    Z.tie_top S B d s' g' w, Z.tie_lim S B d s' g' w, Z.tie_scr S B d s' g' w, Z.tie_app S B d s' g' w, ghost]
  exact Entails.of_eq (by ac_rfl)

theorem zargsF2 (Z : ZeroCMF2 I F W RV D promote zero) (S B : BitVec 64) (d : DeclImg) (s' : I.P.St) (g' : I.G)
    (w : M3W I) (m : Mem 64) (Rf : SepProp) (hp : M3Pure F W RV D promote S B s' g' w)
    (hs : m ⊨ ConLecheX86.F2.Prove.Cap16.PartZero.M3Cells W RV D S B d w ∗ Rf) (hacc : AccD I S B d) :
    ZsArgsOKX2 (Z.zs S B d s' g' w) S :=
  Z.args_of S B d s' g' w m Rf hp hs hacc

theorem zaccF2 (Z : ZeroCMF2 I F W RV D promote zero) (S B : BitVec 64) (d : DeclImg) (s' : I.P.St) (g' : I.G)
    (w : M3W I) (t : MachineData) (hp : M3Pure F W RV D promote S B s' g' w) (hacc : AccD I S B d)
    (hS : t.regs.r14.toBitVec = S) :
    ZsArgsAccX2 (Z.zs S B d s' g' w) t.regs.r14.toBitVec :=
  Z.acc_of S B d s' g' w t hp hacc hS

theorem zpostF2 (Z : ZeroCMF2 I F W RV D promote zero) (S B : BitVec 64) (d : DeclImg) (s' : I.P.St) (g' : I.G)
    (w : M3W I) (lo : BitVec 64) (hp : M3Pure F W RV D promote S B s' g' w) (hlo : I.LoOK g' lo) :
    X2Clear (Z.zs S B d s' g' w) S ∗
    (((S + ConLecheX86.Hand.Flush.ZeroSidePW.oPwmBase) ↦₆₄ (Z.zs S B d s' g' w).pwmP) ∗
        ((S + ConLecheX86.Hand.Flush.ZeroSidePW.oPwmCount) ↦₆₄ 0#64) ∗ (Z.zs S B d s' g' w).pwm.zeroed ∗
        ((Z.zs S B d s' g' w).tbl3 S).zeroed ∗ ((Z.zs S B d s' g' w).mask S).zeroed ∗
        ((S + ConLecheX86.Hand.Flush.ZeroSidePW.oCtxTop) ↦₆₄ 0#64) ∗ ((S + ConLecheX86.Hand.Flush.ZeroSidePW.oAskBase) ↦₆₄ (Z.zs S B d s' g' w).askP) ∗ (Z.zs S B d s' g' w).ask.zeroed ∗ ((Z.zs S B d s' g' w).rk S).zeroed ∗ ((S + ConLecheX86.Hand.Flush.ZeroSidePW.oNq) ↦₆₄ 0#64) ∗ ((S + ConLecheX86.Hand.Flush.ZeroSidePW.oNqA) ↦₆₄ 0#64)) ∗
    (((Z.zs S B d s' g' w).lpu2 S).zeroed ∗ ((S + ConLecheX86.Hand.Flush.ZeroSideLX8.oLpud2N) ↦₆₄ 0#64)) ∗
    (((Z.zs S B d s' g' w).wsc S).zeroed ∗ ((Z.zs S B d s' g' w).llq S).zeroed ∗
        ((S + ConLecheX86.Hand.Flush.ZeroSideLX8.oArenaLimitApp) ↦₆₄ ((Z.zs S B d s' g' w).arenaEnd - 3#64))) ∗
    (((S + ConLecheX86.Hand.Flush.ZeroSideLX.oLxBase) ↦₆₄ (Z.zs S B d s' g' w).lxP) ∗
        (Z.zs S B d s' g' w).lx.zeroed) ∗
    (((Z.zs S B d s' g' w).lpu S).zeroed ∗ ((S + oLpudN) ↦₆₄ 0#64)) ∗
    ((Z.zs S B d s' g' w).t2m.zeroed ∗ (Z.zs S B d s' g' w).t1m.zeroed ∗ (Z.zs S B d s' g' w).roWordsF2 S ∗
        (Z.zs S B d s' g' w).wrWordsF2' S) ∗
      (((Z.zs S B d s' g' w).t15.zeroed ∗ (Z.zs S B d s' g' w).lbv.zeroed ∗
          (Z.zs S B d s' g' w).roWordsJ S) ∗
        ZsPost (Z.zs S B d s' g' w).toZsArgs S) ∗ zfrF2 Z S B d s' g' w ⊢
      ∃∗ p : I.P.St × I.G, ⌜zero s' g' p.1 p.2 ∧ I.LoOK p.2 lo⌝ ∗ Cells I S B d p.1 p.2 := by
  have hj := arena_join B w.img2.us w.sus (Z.len_of S B d s' g' w hp)
  simp only [ZsPost, ConLecheX86.Prove.Cap16.ZeroSide.WalkOut, zfrF2, PostRest,
    sepExists_sepConj_left, sepExists_sepConj_right]
  refine Entails.sepExists_elim fun gw => Entails.sepExists_elim fun aw => ?_
  refine Entails.sepExists_right (Z.sz S B d s' g' w, Z.gz S B d s' g' w gw aw)
    (Entails.pure_right ⟨Z.step_of S B d s' g' w gw aw hp, Z.lo_of S B d s' g' w gw aw lo hlo⟩ ?_)
  refine Entails.trans (Entails.of_eq ?_) (Z.v_after S B d s' g' w gw aw hp)
  simp only [AfterCellsX2, AfterCellsPW, AfterCellsLX8, AfterCellsLX, AfterCellsE7, AfterCellsF2, AfterCellsJ, AfterCells, WalkCond,
    ← hj]
  ac_rfl

def zeroLawsF2 (Z : ZeroCMF2 I F W RV D promote zero) : ZeroLaws F W RV D promote zero where
  zx := Z.zs
  fr := zfrF2 Z
  split := fun S B d s' g' w _ => zsplitF2 Z S B d s' g' w
  args := fun S B d s' g' w m Rf hp hs hacc => zargsF2 Z S B d s' g' w m Rf hp hs hacc
  acc := fun S B d s' g' w t hp hacc hS => zaccF2 Z S B d s' g' w t hp hacc hS
  post := fun S B d s' g' w lo hp hlo => zpostF2 Z S B d s' g' w lo hp hlo

end ConLecheX86.F2.Prove.Cap16.StepZero
