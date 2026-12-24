import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F7.StkView
import ConLecheX86.Compose.LinkF8.Cross11
import ConLecheX86.Hand.Kept.TblHead

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Kept
open ConLecheX86.F2.Prove.View (KeptW KeptOKW)
open ConLecheX86.F2.Prove.F7 (KView XStk cntAt)
open ConLecheX86.Hand.Kept

namespace ConLecheX86.F2.Prove.View.WholeM

/-- The kept image with another sixth tenant. -/
def setXs (k : KeptW) (x : FrXs.Img) : KeptW := { k with mem := { k.mem with fr := { k.mem.fr with xs := x } } }

variable [XHost]

/-- **The kept part at another sixth tenant and another word `hm`** with the same states met before: the tenant's clause is the new one, every other clause
is the old one. -/
theorem keptOKW_setXs {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {L2 : Lim2} {fe : EnvV}
    {img : ConLecheX86.Prove.Store.StoreImg2} {k : KeptW}
    {σ : RState} {x : FrXs.Img} {hm : HmSt} (h : keptOKW M L2 fe img k σ) (hx : FrXs.OK fe { σ with hm := hm } x)
    (ha : hm.ask = σ.hm.ask := by first | rfl | assumption) (hr : hm.rk = σ.hm.rk := by first | rfl | assumption)
    (hh : hm.hot = σ.hm.hot := by first | rfl | assumption) :
    keptOKW M L2 fe img (setXs k x) { σ with hm := hm } := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · exact
      { h1 with
        krel := ⟨{ h1.krel.t12 with }, h1.krel.x.congr rfl rfl, h1.krel.pair.congr rfl rfl rfl⟩
        t89 := { h1.t89 with }
        t11 := { h1.t11 with }
        side := ConLecheX86.Compose.LinkF8.SideRel.congr h1.side rfl rfl rfl
        lrel := h1.lrel.of_eq rfl rfl rfl }
  · exact { h2 with mem := ⟨h2.mem.1, h2.mem.2.setXs hx ha hr hh⟩ }

/-- The kept image with another eighth tenant. -/
def setAsk (k : KeptW) (y : FrAsk.Img) : KeptW := { k with mem := { k.mem with fr := { k.mem.fr with ask := y } } }

/-- **The kept part at another eighth tenant and other states met before**: every other clause is the old one. -/
theorem keptOKW_setAsk {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {L2 : Lim2} {fe : EnvV}
    {img : ConLecheX86.Prove.Store.StoreImg2} {k : KeptW}
    {σ : RState} {y : FrAsk.Img} {m : Std.HashMap Nat AskSlot} (h : keptOKW M L2 fe img k σ)
    (hy : FrAsk.OK fe { σ with hm := { σ.hm with ask := m } } y) :
    keptOKW M L2 fe img (setAsk k y) { σ with hm := { σ.hm with ask := m } } := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · exact
      { h1 with
        krel := ⟨{ h1.krel.t12 with }, h1.krel.x.congr rfl rfl, h1.krel.pair.congr rfl rfl rfl⟩
        t89 := { h1.t89 with }
        t11 := { h1.t11 with }
        side := ConLecheX86.Compose.LinkF8.SideRel.congr h1.side rfl rfl rfl
        lrel := h1.lrel.of_eq rfl rfl rfl }
  · exact { h2 with mem := ⟨h2.mem.1, h2.mem.2.setAsk hy⟩ }

/-- **The kept part at another eighth tenant and other kept answers about recursors**: every other clause is the old one. -/
theorem keptOKW_setRk {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {L2 : Lim2} {fe : EnvV}
    {img : ConLecheX86.Prove.Store.StoreImg2} {k : KeptW}
    {σ : RState} {y : FrAsk.Img} {m : Std.HashMap Nat RkSlot} (h : keptOKW M L2 fe img k σ)
    (hy : FrAsk.OK fe { σ with hm := { σ.hm with rk := m } } y) :
    keptOKW M L2 fe img (setAsk k y) { σ with hm := { σ.hm with rk := m } } := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · exact
      { h1 with
        krel := ⟨{ h1.krel.t12 with }, h1.krel.x.congr rfl rfl, h1.krel.pair.congr rfl rfl rfl⟩
        t89 := { h1.t89 with }
        t11 := { h1.t11 with }
        side := ConLecheX86.Compose.LinkF8.SideRel.congr h1.side rfl rfl rfl
        lrel := h1.lrel.of_eq rfl rfl rfl }
  · exact { h2 with mem := ⟨h2.mem.1, h2.mem.2.setRk hy⟩ }

/-- **The kept part at another eighth tenant and another table of the heads that come back**: every other clause is the old one. -/
theorem keptOKW_setHot {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {L2 : Lim2} {fe : EnvV}
    {img : ConLecheX86.Prove.Store.StoreImg2} {k : KeptW}
    {σ : RState} {y : FrAsk.Img} {ws : List (BitVec 64)} (h : keptOKW M L2 fe img k σ)
    (hy : FrAsk.OK fe { σ with hm := { σ.hm with hot := ws } } y) :
    keptOKW M L2 fe img (setAsk k y) { σ with hm := { σ.hm with hot := ws } } := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · exact
      { h1 with
        krel := ⟨{ h1.krel.t12 with }, h1.krel.x.congr rfl rfl, h1.krel.pair.congr rfl rfl rfl⟩
        t89 := { h1.t89 with }
        t11 := { h1.t11 with }
        side := ConLecheX86.Compose.LinkF8.SideRel.congr h1.side rfl rfl rfl
        lrel := h1.lrel.of_eq rfl rfl rfl }
  · exact { h2 with mem := ⟨h2.mem.1, h2.mem.2.setHot hy⟩ }

/-! ## The cells beside the tenant's -/

/-- The kept tables' cells before the kept memo field, over the map, and the word `S + 3840`. -/
def headW (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S : BitVec 64) (k : KeptW) : SepProp :=
  XCells S k.x ∗ PairCells S k.p ∗ LGCells S k.l ∗ ConLecheX86.Prove.Store.LitCell S k.lr ∗
    DCells S ConLecheX86.Prove.View.oRuleB ConLecheX86.Prove.View.oRuleM ConLecheX86.Prove.View.oRuleS k.rule ∗
    DCells S ConLecheX86.Prove.View.oLeqvB ConLecheX86.Prove.View.oLeqvM ConLecheX86.Prove.View.oLeqvS k.leqv ∗
    ((S + 928#64) ↦₆₄ k.wb) ∗ ((S + 532#64) ↦₃₂ k.gen) ∗ (k.wb ↦₆₄* k.walk) ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) k.lsp ∗
    ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗ k.lbvI.cells S ∗ ConLecheX86.Prove.Store.T1MCells S k.t1m ∗
    ConLecheX86.Prove.Store.T2MCells S k.t2m ∗ ((S + 3840#64) ↦₆₄ k.irK48)

omit [XHost] in
/-- **The kept tables' cells are the head and the kept memo field's.** -/
theorem keptCellsW_head (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S B : BitVec 64) (k : KeptW) :
    keptCellsW M S B k = headW M S k ∗ ConLecheX86.F2.Prove.Kept.MemoTable.tblAll S k.mem := by
  simp only [keptCellsW, headW, ConLecheX86.F2.Prove.View.irTailW, sepConj_assoc]

/-- The kept memo field's cells without the counts' and the masks' tables and without the single words. -/
def memNT (S : BitVec 64) (m : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) : SepProp :=
  TblHead.tblHead S m ∗ TblHead.tblLow S m ∗ FrLpu.cells S m.fr.lpu ∗ FrLx.cells S m.fr.lx ∗ FrWsc.cells S m.fr.wsc ∗ FrLlq.cells S m.fr.llq ∗
    FrPwm.cells S m.fr.pwm ∗ FrXs.stkCells S m.fr.xs ∗ FrCtx.cells S m.fr.ctx ∗ FrAsk.cells S m.fr.ask ∗ FrHome.cells S m.fr.home ∗ FrLater.cells S m.fr.later ∗ ((S + 3888#64) ↦₃₂ m.fr.len)

/-- The kept memo field's cells without the counts' table. -/
def memNC (S : BitVec 64) (m : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) : SepProp :=
  TblHead.tblHead S m ∗ TblHead.tblLow S m ∗ FrLpu.cells S m.fr.lpu ∗ FrLx.cells S m.fr.lx ∗ FrWsc.cells S m.fr.wsc ∗ FrLlq.cells S m.fr.llq ∗
    FrPwm.cells S m.fr.pwm ∗ FrXs.maskCells S m.fr.xs ∗ HmW.cells S m.fr.xs.w ∗ FrXs.stkCells S m.fr.xs ∗ FrCtx.cells S m.fr.ctx ∗ FrAsk.cells S m.fr.ask ∗ FrHome.cells S m.fr.home ∗ FrLater.cells S m.fr.later ∗ ((S + 3888#64) ↦₃₂ m.fr.len)

/-- The kept memo field's cells without the masks' table. -/
def memNM (S : BitVec 64) (m : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) : SepProp := memNT S m ∗ FrXs.cntCells S m.fr.xs ∗ HmW.cells S m.fr.xs.w

/-- The kept memo field's cells without the single words. -/
def memNSw (S : BitVec 64) (m : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) : SepProp := memNT S m ∗ FrXs.cntCells S m.fr.xs ∗ FrXs.maskCells S m.fr.xs

/-- The kept memo field's cells without the table of the states met before and its address. -/
def memNA (S : BitVec 64) (m : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) : SepProp :=
  TblHead.tblHead S m ∗ TblHead.tblLow S m ∗ FrLpu.cells S m.fr.lpu ∗ FrLx.cells S m.fr.lx ∗ FrWsc.cells S m.fr.wsc ∗ FrLlq.cells S m.fr.llq ∗
    FrPwm.cells S m.fr.pwm ∗ FrXs.cells S m.fr.xs ∗ FrCtx.cells S m.fr.ctx ∗ FrHome.cells S m.fr.home ∗ FrLater.cells S m.fr.later ∗ ((S + 3888#64) ↦₃₂ m.fr.len)

omit [XHost] in
theorem tblAll_eq_ask (S : BitVec 64) (m : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) :
    ConLecheX86.F2.Prove.Kept.MemoTable.tblAll S m = memNA S m ∗ FrAsk.cells S m.fr.ask := by
  rw [TblHead.tblAll_eq_head]
  simp only [ConLecheX86.F2.Prove.Kept.MemoTable.frCells, memNA]
  ac_rfl

omit [XHost] in
theorem tblAll_eq_mask (S : BitVec 64) (m : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) :
    ConLecheX86.F2.Prove.Kept.MemoTable.tblAll S m = memNM S m ∗ FrXs.maskCells S m.fr.xs := by
  rw [TblHead.tblAll_eq_head]
  simp only [ConLecheX86.F2.Prove.Kept.MemoTable.frCells, memNM, memNT, FrXs.cells, FrXs.tabCells]
  ac_rfl

omit [XHost] in
theorem tblAll_eq_sw (S : BitVec 64) (m : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) :
    ConLecheX86.F2.Prove.Kept.MemoTable.tblAll S m = memNSw S m ∗ HmW.cells S m.fr.xs.w := by
  rw [TblHead.tblAll_eq_head]
  simp only [ConLecheX86.F2.Prove.Kept.MemoTable.frCells, memNSw, memNT, FrXs.cells, FrXs.tabCells]
  ac_rfl

omit [XHost] in
theorem tblAll_eq_cnt (S : BitVec 64) (m : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) :
    ConLecheX86.F2.Prove.Kept.MemoTable.tblAll S m = memNC S m ∗ FrXs.cntCells S m.fr.xs := by
  rw [TblHead.tblAll_eq_head]
  simp only [ConLecheX86.F2.Prove.Kept.MemoTable.frCells, memNC, FrXs.cells, FrXs.tabCells]
  ac_rfl

/-- The seventh tenant's cells without the eight bytes at `S + 3712`. -/
def ctxNW (S : BitVec 64) (f : FrCtx.Img) : SepProp := ((S + 3672#64) ↦₆₄ f.top) ∗ ((S + 3680#64) ↦₃₂ f.low) ∗ X86WP.Heap.pointsToWords32 (S + 277872640#64) f.ws ∗
  ConLecheX86.F2.Prove.Ctx.PlaceCells S f.first f.left f.ser f.sers f.tab ∗ ConLecheX86.F2.Prove.Ctx.FvCells S f.fv

/-- The kept memo field's cells without the explicit stack and without the eight bytes at `S + 3712`. -/
def memNW (S : BitVec 64) (m : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) : SepProp :=
  TblHead.tblHead S m ∗ TblHead.tblLow S m ∗ FrLpu.cells S m.fr.lpu ∗ FrLx.cells S m.fr.lx ∗ FrWsc.cells S m.fr.wsc ∗ FrLlq.cells S m.fr.llq ∗
    FrPwm.cells S m.fr.pwm ∗ FrXs.tabCells S m.fr.xs ∗ ctxNW S m.fr.ctx ∗ FrAsk.cells S m.fr.ask ∗ FrHome.cells S m.fr.home ∗ FrLater.cells S m.fr.later ∗ ((S + 3888#64) ↦₃₂ m.fr.len)

omit [XHost] in
theorem tblNS_word (S : BitVec 64) (m : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) : TblHead.tblNS S m = (memNW S m ∗ memRegion (S + 3712#64) 8) := by
  simp only [TblHead.tblNS, ConLecheX86.F2.Prove.Kept.MemoTable.frCellsNS, memNW, ctxNW, FrCtx.cells, FrCtx.tabCells, FrCtx.placeCells, FrCtx.scr]
  ac_rfl

/-! ## The interface at the whole view -/

/-- **The knot's whole view holds the explicit stack and the counts' table.** -/
def wholeStk (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    (wholeKView M L).Stk where
  get := fun k : KeptW => ⟨k.mem.fr.xs.top, k.mem.fr.xs.lim⟩
  set := fun (k : KeptW) s => setXs k ⟨s.top, s.lim, k.mem.fr.xs.cnt, k.mem.fr.xs.mask, k.mem.fr.xs.w⟩
  rest := fun S _ (k : KeptW) => headW M S k ∗ TblHead.tblNS S k.mem
  cells := fun S B (k : KeptW) => by
    show keptCellsW M S B k = _
    rw [keptCellsW_head, TblHead.tblAll_eq_stk, ← sepConj_assoc]
    rfl
  rest_set := fun _ _ _ _ => rfl
  get_set := fun _ _ => rfl
  set_get := fun _ => rfl
  set_set := fun _ _ _ => rfl
  ok_set := fun {_ _ _ _} s h => keptOKW_setXs h (h.2.mem.2.2.2.2.2.2.1.setStk s.top s.lim)
  ok_room := fun {_ _ _ _} h => h.2.mem.2.2.2.2.2.2.1.room
  acc := fun {_ _ _} h => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hx, -⟩, -⟩ := h
    exact hx
  acc_set := fun {_ _ _ _} h hs => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, t, f1, f2, f3, f4, f5, ⟨-, hc⟩, fc⟩ := h
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, t, f1, f2, f3, f4, f5, ⟨hs, hc⟩, fc⟩
  geom := fun {k k'} h => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨h1, h2, -⟩, -⟩ := h
    show (⟨_, _⟩ : XStk) = ⟨_, _⟩
    rw [h1, h2]
  geom_set := fun {k k' s} h => by
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, t, f1, f2, f3, f4, f5,
      ⟨-, -, hl⟩, gc⟩ := h
    exact ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, t, f1, f2, f3, f4, f5,
      ⟨rfl, rfl, hl⟩, gc⟩
  cnt := fun k : KeptW => k.mem.fr.xs.cnt
  setCnt := fun (k : KeptW) ws => setXs k { k.mem.fr.xs with cnt := ws }
  restC := fun S _ (k : KeptW) => headW M S k ∗ memNC S k.mem
  cellsC := fun S B (k : KeptW) => by
    show keptCellsW M S B k = _
    rw [keptCellsW_head, tblAll_eq_cnt, ← sepConj_assoc]
    rfl
  restC_set := fun _ _ _ _ => rfl
  cnt_set := fun _ _ => rfl
  ok_cnt := fun {_ _ _ _} h => ⟨h.2.mem.2.2.2.2.2.2.1.counts, h.2.mem.2.2.2.2.2.2.1.2.1⟩
  ok_setCnt := fun {_ _ _ _ _} h hl => keptOKW_setXs h (h.2.mem.2.2.2.2.2.2.1.setCnt hl)
  accC := fun {_ _ _} h => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨-, hc, -⟩, -⟩ := h
    exact hc
  accC_set := fun {S _ k ws} h hl => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, t, f1, f2, f3, f4, f5, ⟨hs, hc, hm⟩, fc⟩ := h
    refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, t, f1, f2, f3, f4, f5, ⟨hs, ?_, hm⟩, fc⟩
    show WrOK _ (8 * ws.length)
    rw [hl]; exact hc
  geomC_set := fun {_ _} hl => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ConLecheX86.F2.Prove.Kept.MemoTable.TblSame.refl _, FrLpu.Same.refl _, FrLx.Same.refl _, FrWsc.Same.refl _,
    FrLlq.Same.refl _, FrPwm.Same.refl _, ⟨rfl, rfl, hl, rfl⟩, FrCtx.Same.refl _, FrAsk.Same.refl _, FrHome.Same.refl _, FrLater.Same.refl _⟩
  get_setCnt := fun _ _ => rfl
  cnt_setStk := fun _ _ => rfl
  mask := fun k : KeptW => k.mem.fr.xs.mask
  setMask := fun (k : KeptW) ws => setXs k { k.mem.fr.xs with mask := ws }
  restM := fun S _ (k : KeptW) => headW M S k ∗ memNM S k.mem
  cellsM := fun S B (k : KeptW) => by
    show keptCellsW M S B k = _
    rw [keptCellsW_head, tblAll_eq_mask, ← sepConj_assoc]
    rfl
  restM_set := fun _ _ _ _ => rfl
  mask_set := fun _ _ => rfl
  ok_mask := fun {_ _ _ _} h => ⟨h.2.mem.2.2.2.2.2.2.1.masks, h.2.mem.2.2.2.2.2.2.1.2.2.1, h.2.mem.2.2.2.2.2.2.1.2.2.2⟩
  ok_setMask := fun {_ _ _ _ _} h hl hr => keptOKW_setXs h (h.2.mem.2.2.2.2.2.2.1.setMask hl hr)
  accM := fun {_ _ _} h => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨-, -, hm⟩, -⟩ := h
    exact hm
  accM_set := fun {S _ k ws} h hl => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, t, f1, f2, f3, f4, f5, ⟨hs, hc, hm⟩, fc⟩ := h
    refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, t, f1, f2, f3, f4, f5, ⟨hs, hc, ?_⟩, fc⟩
    show WrOK _ (8 * ws.length)
    rw [hl]; exact hm
  geomM_set := fun {_ _} hl => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ConLecheX86.F2.Prove.Kept.MemoTable.TblSame.refl _, FrLpu.Same.refl _, FrLx.Same.refl _, FrWsc.Same.refl _,
    FrLlq.Same.refl _, FrPwm.Same.refl _, ⟨rfl, rfl, rfl, hl⟩, FrCtx.Same.refl _, FrAsk.Same.refl _, FrHome.Same.refl _, FrLater.Same.refl _⟩
  get_setMask := fun _ _ => rfl
  mask_setStk := fun _ _ => rfl
  cnt_setMask := fun _ _ => rfl
  mask_setCnt := fun _ _ => rfl
  askB := fun k : KeptW => k.mem.fr.ask.base
  ask := fun k : KeptW => k.mem.fr.ask.us
  setAsk := fun (k : KeptW) us => setAsk k (k.mem.fr.ask.setUs us)
  restA := fun S _ (k : KeptW) => (headW M S k ∗ memNA S k.mem) ∗ FrAsk.rkCells S k.mem.fr.ask ∗ FrAsk.hotCells S k.mem.fr.ask
  cellsA := fun S B (k : KeptW) => by
    show keptCellsW M S B k = _
    rw [keptCellsW_head, tblAll_eq_ask, FrAsk.cells_us]
    ac_rfl
  restA_set := fun _ _ _ _ => rfl
  askB_set := fun _ _ => rfl
  ask_set := fun {k _} hl => FrAsk.Img.setUs_us k.mem.fr.ask hl
  ok_ask := fun {_ _ _ _} h => by
    have ha := h.2.mem.2.2.2.2.2.2.2.2.1
    exact ⟨ha.1.1, by have h2 := ha.1.2.2; rw [ha.1.2.1, FrAsk.ASK_WORDS_eq] at h2; exact h2, ha.2.1⟩
  ok_setAsk := fun {_ _ _ _ _ _} h hl ht hv => keptOKW_setAsk h (FrAsk.OK.setUs h.2.mem.2.2.2.2.2.2.2.2.1 hl ht hv)
  accA := fun {_ _ k} h => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ha, -⟩ := h
    refine ⟨?_, ha.2.1⟩
    have e : 4 * (k.mem.fr.ask.us).length = 8 * k.mem.fr.ask.ws.length := by rw [FrAsk.Img.us, FrAsk.halves_length]; lia
    rw [e]; exact ha.1
  accA_set := fun {S _ k us} h hl => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, t, f1, f2, f3, f4, f5, f6, f7, ha, fh⟩ := h
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, t, f1, f2, f3, f4, f5, f6, f7, FrAsk.Acc.same (S := S) (FrAsk.Same.setUs k.mem.fr.ask hl) ha, fh⟩
  geomA := fun {k k'} h => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ha, -⟩ := h
    exact ⟨ha.1.symm, by show (FrAsk.halves k'.mem.fr.ask.ws).length = (FrAsk.halves k.mem.fr.ask.ws).length; rw [FrAsk.halves_length, FrAsk.halves_length, ha.2.1]⟩
  geomA_set := fun {k _} hl => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ConLecheX86.F2.Prove.Kept.MemoTable.TblSame.refl _, FrLpu.Same.refl _, FrLx.Same.refl _, FrWsc.Same.refl _,
    FrLlq.Same.refl _, FrPwm.Same.refl _, FrXs.Same.refl _, FrCtx.Same.refl _, FrAsk.Same.setUs k.mem.fr.ask hl, FrHome.Same.refl _, FrLater.Same.refl _⟩
  get_setAsk := fun _ _ => rfl
  cnt_setAsk := fun _ _ => rfl
  mask_setAsk := fun _ _ => rfl
  ask_setStk := fun _ _ => rfl
  ask_setCnt := fun _ _ => rfl
  ask_setMask := fun _ _ => rfl
  sw := fun k : KeptW => k.mem.fr.xs.w
  setSw := fun (k : KeptW) p => setXs k { k.mem.fr.xs with w := p }
  restSw := fun S _ (k : KeptW) => headW M S k ∗ memNSw S k.mem
  cellsSw := fun S B (k : KeptW) => by
    show keptCellsW M S B k = _
    rw [keptCellsW_head, tblAll_eq_sw, ← sepConj_assoc]
  restSw_set := fun _ _ _ _ => rfl
  sw_set := fun _ _ => rfl
  ok_sw := fun {_ _ _ _} h => h.2.mem.2.2.2.2.2.2.1.words
  ok_setSw := fun {_ _ _ _} p h => keptOKW_setXs h (h.2.mem.2.2.2.2.2.2.1.setW p)
  accSw_set := fun {_ _ _} _ h => h
  geomSw_set := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ConLecheX86.F2.Prove.Kept.MemoTable.TblSame.refl _, FrLpu.Same.refl _, FrLx.Same.refl _, FrWsc.Same.refl _,
    FrLlq.Same.refl _, FrPwm.Same.refl _, ⟨rfl, rfl, rfl, rfl⟩, FrCtx.Same.refl _, FrAsk.Same.refl _, FrHome.Same.refl _, FrLater.Same.refl _⟩
  get_setSw := fun _ _ => rfl
  cnt_setSw := fun _ _ => rfl
  mask_setSw := fun _ _ => rfl
  ask_setSw := fun _ _ => rfl
  sw_setStk := fun _ _ => rfl
  sw_setCnt := fun _ _ => rfl
  sw_setMask := fun _ _ => rfl
  sw_setAsk := fun _ _ => rfl
  restW := fun S _ (k : KeptW) => headW M S k ∗ memNW S k.mem
  rest_word := fun S _ (k : KeptW) => by
    show (headW M S k ∗ TblHead.tblNS S k.mem) = _
    rw [tblNS_word, sepConj_assoc]
  rk := fun k : KeptW => k.mem.fr.ask.rk
  setRk := fun (k : KeptW) ws => setAsk k { k.mem.fr.ask with rk := ws }
  restR := fun S _ (k : KeptW) => (headW M S k ∗ memNA S k.mem) ∗ ((S + 3688#64) ↦₆₄ k.mem.fr.ask.base) ∗ (k.mem.fr.ask.base ↦₆₄* k.mem.fr.ask.ws) ∗
    FrAsk.hotCells S k.mem.fr.ask
  cellsR := fun S B (k : KeptW) => by
    show keptCellsW M S B k = _
    rw [keptCellsW_head, tblAll_eq_ask]
    show _ = _ ∗ FrAsk.rkCells S k.mem.fr.ask
    unfold FrAsk.cells
    ac_rfl
  restR_set := fun _ _ _ _ => rfl
  rk_set := fun _ _ => rfl
  ok_rk := fun {_ _ _ _} h => ⟨h.2.mem.2.2.2.2.2.2.2.2.1.rkTab, h.2.mem.2.2.2.2.2.2.2.2.1.rkLive⟩
  ok_setRk := fun {_ _ _ _ _ _} h ht hv => keptOKW_setRk h (h.2.mem.2.2.2.2.2.2.2.2.1.setRk ht hv)
  accR := fun {_ _ _} h => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ha, -⟩ := h
    exact ha.2.2.1
  accR_set := fun {S _ k ws} h hl => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, t, f1, f2, f3, f4, f5, f6, f7, ha, fh⟩ := h
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, t, f1, f2, f3, f4, f5, f6, f7, FrAsk.Acc.same (S := S) (FrAsk.Same.setRk k.mem.fr.ask hl) ha, fh⟩
  geomR_set := fun {k _} hl => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ConLecheX86.F2.Prove.Kept.MemoTable.TblSame.refl _, FrLpu.Same.refl _, FrLx.Same.refl _, FrWsc.Same.refl _,
    FrLlq.Same.refl _, FrPwm.Same.refl _, FrXs.Same.refl _, FrCtx.Same.refl _, FrAsk.Same.setRk k.mem.fr.ask hl, FrHome.Same.refl _, FrLater.Same.refl _⟩
  hot := fun k : KeptW => k.mem.fr.ask.hot
  setHot := fun (k : KeptW) ws => setAsk k { k.mem.fr.ask with hot := ws }
  restH := fun S _ (k : KeptW) => (headW M S k ∗ memNA S k.mem) ∗ ((S + 3688#64) ↦₆₄ k.mem.fr.ask.base) ∗ (k.mem.fr.ask.base ↦₆₄* k.mem.fr.ask.ws) ∗
    FrAsk.rkCells S k.mem.fr.ask
  cellsH := fun S B (k : KeptW) => by
    show keptCellsW M S B k = _
    rw [keptCellsW_head, tblAll_eq_ask]
    show _ = _ ∗ FrAsk.hotCells S k.mem.fr.ask
    unfold FrAsk.cells
    ac_rfl
  restH_set := fun _ _ _ _ => rfl
  hot_set := fun _ _ => rfl
  ok_hot := fun {_ _ _ _} h => ⟨h.2.mem.2.2.2.2.2.2.2.2.1.hots, h.2.mem.2.2.2.2.2.2.2.2.1.hotLive⟩
  ok_setHot := fun {_ _ _ _ _} h hl hv => keptOKW_setHot h (h.2.mem.2.2.2.2.2.2.2.2.1.setHot hl hv)
  accH := fun {_ _ _} h => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ha, -⟩ := h
    exact ha.2.2.2
  accH_set := fun {S _ k ws} h hl => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, t, f1, f2, f3, f4, f5, f6, f7, ha, fh⟩ := h
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, t, f1, f2, f3, f4, f5, f6, f7, FrAsk.Acc.same (S := S) (FrAsk.Same.setHot k.mem.fr.ask hl) ha, fh⟩
  geomH_set := fun {k _} hl => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ConLecheX86.F2.Prove.Kept.MemoTable.TblSame.refl _, FrLpu.Same.refl _, FrLx.Same.refl _, FrWsc.Same.refl _,
    FrLlq.Same.refl _, FrPwm.Same.refl _, FrXs.Same.refl _, FrCtx.Same.refl _, FrAsk.Same.setHot k.mem.fr.ask hl, FrHome.Same.refl _, FrLater.Same.refl _⟩
  get_setHot := fun _ _ => rfl
  cnt_setHot := fun _ _ => rfl
  mask_setHot := fun _ _ => rfl
  ask_setHot := fun _ _ => rfl
  sw_setHot := fun _ _ => rfl
  hot_setStk := fun _ _ => rfl
  hot_setCnt := fun _ _ => rfl
  hot_setMask := fun _ _ => rfl
  hot_setAsk := fun _ _ => rfl
  hot_setSw := fun _ _ => rfl

end ConLecheX86.F2.Prove.View.WholeM
