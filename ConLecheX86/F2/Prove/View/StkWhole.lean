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

/-- **The kept part at another sixth tenant and another word `hm`**: the tenant's clause is the new one, every other clause
is the old one. -/
theorem keptOKW_setXs {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {L2 : Lim2} {fe : EnvV}
    {img : ConLecheX86.Prove.Store.StoreImg2} {k : KeptW}
    {σ : RState} {x : FrXs.Img} {hm : HmSt} (h : keptOKW M L2 fe img k σ) (hx : FrXs.OK fe { σ with hm := hm } x) :
    keptOKW M L2 fe img (setXs k x) { σ with hm := hm } := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · exact
      { h1 with
        krel := ⟨{ h1.krel.t12 with }, h1.krel.x.congr rfl rfl, h1.krel.pair.congr rfl rfl⟩
        t89 := { h1.t89 with }
        t11 := { h1.t11 with }
        side := ConLecheX86.Compose.LinkF8.SideRel.congr h1.side rfl rfl rfl
        lrel := h1.lrel.of_eq rfl rfl rfl }
  · exact { h2 with mem := ⟨h2.mem.1, h2.mem.2.setXs hx⟩ }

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

/-- The kept memo field's cells without the counts' table. -/
def memNC (S : BitVec 64) (m : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) : SepProp :=
  TblHead.tblHead S m ∗ TblHead.tblLow S m ∗ FrLpu.cells S m.fr.lpu ∗ FrLx.cells S m.fr.lx ∗ FrWsc.cells S m.fr.wsc ∗ FrLlq.cells S m.fr.llq ∗
    FrPwm.cells S m.fr.pwm ∗ FrXs.stkCells S m.fr.xs

omit [XHost] in
theorem tblAll_eq_cnt (S : BitVec 64) (m : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) :
    ConLecheX86.F2.Prove.Kept.MemoTable.tblAll S m = memNC S m ∗ FrXs.cntCells S m.fr.xs := by
  rw [TblHead.tblAll_eq_head]
  simp only [ConLecheX86.F2.Prove.Kept.MemoTable.frCells, memNC, FrXs.cells]
  ac_rfl

/-! ## The interface at the whole view -/

/-- **The knot's whole view holds the explicit stack and the counts' table.** -/
def wholeStk (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    (wholeKView M L).Stk where
  get := fun k : KeptW => ⟨k.mem.fr.xs.top, k.mem.fr.xs.lim⟩
  set := fun (k : KeptW) s => setXs k ⟨s.top, s.lim, k.mem.fr.xs.cnt⟩
  rest := fun S _ (k : KeptW) => headW M S k ∗ TblHead.tblNS S k.mem
  cells := fun S B (k : KeptW) => by
    show keptCellsW M S B k = _
    rw [keptCellsW_head, TblHead.tblAll_eq_stk, ← sepConj_assoc]
    rfl
  rest_set := fun _ _ _ _ => rfl
  get_set := fun _ _ => rfl
  set_get := fun _ => rfl
  set_set := fun _ _ _ => rfl
  ok_set := fun {_ _ _ _} s h => keptOKW_setXs h (h.2.mem.2.2.2.2.2.2.setStk s.top s.lim)
  ok_room := fun {_ _ _ _} h => h.2.mem.2.2.2.2.2.2.room
  acc := fun {_ _ _} h => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hx, -⟩ := h
    exact hx
  acc_set := fun {_ _ _ _} h hs => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, t, f1, f2, f3, f4, f5, -, hc⟩ := h
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, t, f1, f2, f3, f4, f5, hs, hc⟩
  geom := fun {k k'} h => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h1, h2, -⟩ := h
    show (⟨_, _⟩ : XStk) = ⟨_, _⟩
    rw [h1, h2]
  geom_set := fun {k k' s} h => by
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, t, f1, f2, f3, f4, f5,
      -, -, hl⟩ := h
    exact ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, t, f1, f2, f3, f4, f5,
      rfl, rfl, hl⟩
  cnt := fun k : KeptW => k.mem.fr.xs.cnt
  setCnt := fun (k : KeptW) ws => setXs k { k.mem.fr.xs with cnt := ws }
  restC := fun S _ (k : KeptW) => headW M S k ∗ memNC S k.mem
  cellsC := fun S B (k : KeptW) => by
    show keptCellsW M S B k = _
    rw [keptCellsW_head, tblAll_eq_cnt, ← sepConj_assoc]
    rfl
  restC_set := fun _ _ _ _ => rfl
  cnt_set := fun _ _ => rfl
  ok_cnt := fun {_ _ _ _} h => ⟨h.2.mem.2.2.2.2.2.2.counts, h.2.mem.2.2.2.2.2.2.2⟩
  ok_setCnt := fun {_ _ _ _ _} h hl => keptOKW_setXs h (h.2.mem.2.2.2.2.2.2.setCnt hl)
  accC := fun {_ _ _} h => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hc⟩ := h
    exact hc
  accC_set := fun {S _ k ws} h hl => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, t, f1, f2, f3, f4, f5, hs, hc⟩ := h
    refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, t, f1, f2, f3, f4, f5, hs, ?_⟩
    show WrOK _ (8 * ws.length)
    rw [hl]; exact hc
  geomC_set := fun {_ _} hl => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ConLecheX86.F2.Prove.Kept.MemoTable.TblSame.refl _, FrLpu.Same.refl _, FrLx.Same.refl _, FrWsc.Same.refl _,
    FrLlq.Same.refl _, FrPwm.Same.refl _, rfl, rfl, hl⟩
  get_setCnt := fun _ _ => rfl
  cnt_setStk := fun _ _ => rfl

end ConLecheX86.F2.Prove.View.WholeM
