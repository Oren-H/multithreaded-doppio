import ConLecheX86.F2.Prove.Walk.WkFull
import ConLecheX86.Prove.Walk.Wrap

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.Walk (aWords StampsLe)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc)

namespace ConLecheX86.F2.Prove.Walk

structure TwoSt where
  n : NumSt
  gen : BitVec 32
  wb : BitVec 64
  ws : List (BitVec 64)

structure TwoOK (c : TwoSt) : Prop where
  num : NumOK c.n
  len : c.ws.length = aWords
  fit : c.wb.toNat + 8 * aWords ≤ 2 ^ 64
  stamps : StampsLe c.gen c.ws

def OldCells (S : BitVec 64) (c : TwoSt) : SepProp := ((S + 532#64) ↦₃₂ c.gen) ∗ ((S + 928#64) ↦₆₄ c.wb) ∗ (c.wb ↦₆₄* c.ws)

def TwoCells (S : BitVec 64) (c : TwoSt) : SepProp := NumCells S c.n ∗ OldCells S c ∗ memRegion (S + 3920#64) 8

def TwoWalk (S lim : BitVec 64) (c : TwoSt) : SepProp := ((S + 56#64) ↦₆₄ lim) ∗ TwoCells S c

def TwoAcc [XHost] (S : BitVec 64) (c : TwoSt) : Prop := NumAcc S ∧ WrOK (S + 532#64) 4 ∧ RdOK (S + 928#64) 8 ∧ WrOK c.wb (8 * aWords)

theorem twoCells_mark (S : BitVec 64) (c : TwoSt) : ∃ F, TwoCells S c = ((S + 96#64) ↦₆₄ c.n.wk.mark) ∗ F := by
  refine ⟨((S + 3640#64) ↦₃₂ ConLecheX86.F2.Prove.Walk.Wn.numW c.n.num) ∗ ((S + 3644#64) ↦₃₂ ConLecheX86.F2.Prove.Walk.Wn.numW c.n.old) ∗ ((S + 3648#64) ↦₆₄ ConLecheX86.Hand.Kept.wnStep) ∗
    ((S + ConLecheX86.F2.Prove.Walk.Wn.oWn) ↦₆₄* c.n.wn) ∗ ((S + 3896#64) ↦₃₂ c.n.wk.tree) ∗ ((S + 3900#64) ↦₃₂ c.n.wk.turn) ∗ ((S + 3936#64) ↦₆₄ c.n.wk.acct) ∗ ((S + 3944#64) ↦₆₄ c.n.wk.took) ∗
    ((S + 3904#64) ↦₃₂ c.n.wk.ser) ∗ ((S + 3908#64) ↦₃₂ c.n.wk.ents) ∗ ((S + 3912#64) ↦₃₂ c.n.wk.kept) ∗ ((S + ConLecheX86.Hand.Kept.WkTab.oNd) ↦₆₄* c.n.wk.nodes) ∗
    ((S + ConLecheX86.Hand.Kept.WkTab.oWk1) ↦₆₄* c.n.wk.tab.take (2 * ConLecheX86.Hand.Kept.WkTab.wkFront)) ∗
    ((S + ConLecheX86.Hand.Kept.WkTab.oWk) ↦₆₄* c.n.wk.tab.drop (2 * ConLecheX86.Hand.Kept.WkTab.wkFront)) ∗ OldCells S c ∗ memRegion (S + 3920#64) 8, ?_⟩
  simp only [TwoCells, NumCells, ConLecheX86.Hand.Kept.WkTab.WkCells, ConLecheX86.Hand.Kept.WkTab.wkHints]
  ac_rfl

theorem twoCells_noro (S : BitVec 64) (c : TwoSt) : (TwoCells S c).NoRO :=
  NoRO.sepConj (ConLecheX86.F2.Prove.Walk.Wn.numCells_noro S c.n) (NoRO.sepConj (NoRO.sepConj (NoRO.pointsTo32 _ _) (NoRO.sepConj (NoRO.pointsTo64 _ _) (NoRO.pointsToWords64 _ _))) (NoRO.memRegion _ _))

end ConLecheX86.F2.Prove.Walk
