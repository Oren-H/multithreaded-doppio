import ConLecheX86.F2.Prove.Walk.WnGBase
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

theorem numCells_mark (S : BitVec 64) (c : ConLecheX86.F2.Prove.Walk.Wn.NumSt) :
    ∃ Z : SepProp, ConLecheX86.F2.Prove.Walk.Wn.NumCells S c = ((S + 96#64) ↦₆₄ c.wk.mark) ∗ Z := by
  refine ⟨((S + 3640#64) ↦₃₂ Wn.numW c.num) ∗ ((S + 3644#64) ↦₃₂ Wn.numW c.old) ∗ ((S + 3648#64) ↦₆₄ ConLecheX86.Hand.Kept.wnStep) ∗ ((S + Wn.oWn) ↦₆₄* c.wn) ∗
    (((S + 3896#64) ↦₃₂ c.wk.tree) ∗ ((S + 3900#64) ↦₃₂ c.wk.turn) ∗ ((S + 3904#64) ↦₃₂ c.wk.ser) ∗ ((S + 3908#64) ↦₃₂ c.wk.ents) ∗ ((S + 3936#64) ↦₆₄ c.wk.acct) ∗ ((S + 3944#64) ↦₆₄ c.wk.took) ∗ ((S + 3912#64) ↦₃₂ c.wk.kept) ∗ ((S + ConLecheX86.Hand.Kept.WkTab.oNd) ↦₆₄* c.wk.nodes)) ∗
    ((S + ConLecheX86.Hand.Kept.WkTab.oWk1) ↦₆₄* c.wk.tab.take (2 * ConLecheX86.Hand.Kept.WkTab.wkFront)) ∗ ((S + ConLecheX86.Hand.Kept.WkTab.oWk) ↦₆₄* c.wk.tab.drop (2 * ConLecheX86.Hand.Kept.WkTab.wkFront)), ?_⟩
  unfold Wn.NumCells ConLecheX86.Hand.Kept.WkTab.WkCells ConLecheX86.Hand.Kept.WkTab.wkHints
  generalize (S + 3640#64) ↦₃₂ Wn.numW c.num = A1
  generalize (S + 3644#64) ↦₃₂ Wn.numW c.old = A2
  generalize (S + 3648#64) ↦₆₄ ConLecheX86.Hand.Kept.wnStep = A3
  generalize (S + Wn.oWn) ↦₆₄* c.wn = A4
  generalize (S + 3896#64) ↦₃₂ c.wk.tree = A5
  generalize (S + 3900#64) ↦₃₂ c.wk.turn = A6
  generalize (S + 96#64) ↦₆₄ c.wk.mark = A7
  generalize (S + 3904#64) ↦₃₂ c.wk.ser = A8
  generalize (S + 3908#64) ↦₃₂ c.wk.ents = A9
  generalize (S + 3936#64) ↦₆₄ c.wk.acct = A13
  generalize (S + 3944#64) ↦₆₄ c.wk.took = A14
  generalize (S + 3912#64) ↦₃₂ c.wk.kept = A15
  generalize (S + ConLecheX86.Hand.Kept.WkTab.oNd) ↦₆₄* c.wk.nodes = A10
  generalize (S + ConLecheX86.Hand.Kept.WkTab.oWk1) ↦₆₄* c.wk.tab.take (2 * ConLecheX86.Hand.Kept.WkTab.wkFront) = A11
  generalize (S + ConLecheX86.Hand.Kept.WkTab.oWk) ↦₆₄* c.wk.tab.drop (2 * ConLecheX86.Hand.Kept.WkTab.wkFront) = A12
  ac_rfl

@[irreducible] noncomputable def MarkRest (S wbase : BitVec 64) (m : MemN) : SepProp :=
  (((S + 532#64) ↦₃₂ m.gen) ∗ ((S + 928#64) ↦₆₄ wbase) ∗ (wbase ↦₆₄* m.ws) ∗ ((S + 3840#64) ↦₆₄ m.c48)) ∗ (numCells_mark S m.nst).choose

theorem oldPart_mark (S wbase : BitVec 64) (m : MemN) : OldPart S wbase m = ((S + 96#64) ↦₆₄ m.nst.wk.mark) ∗ MarkRest S wbase m := by
  unfold MarkRest OldPart
  have h := (numCells_mark S m.nst).choose_spec
  generalize (numCells_mark S m.nst).choose = Z at h ⊢
  rw [h]
  exact sepConj_left_comm _ _ _

theorem law_of_cells {V : Tables2} {x : GoMArgs V} {A B R : SepProp} {bb S : BitVec 64} {c : St V} {m : DataMem} (h : m ⊨ A ∗ B ∗ (cellsAt x bb S c ∗ R)) :
    x.lim.toNat ≤ c.ws.nst.wk.mark.toNat := by
  have e : (A ∗ B ∗ (cellsAt x bb S c ∗ R)) = MarkLaw x.mark x.lim c.ws ∗ (A ∗ B ∗ ((StoreCells2 bb S c.img ∗ V.cells S c.vi ∗ StateCells S x.lim x.top x.k ∗ OldPart S x.wbase c.ws ∗
      ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs) ∗ R)) := by
    unfold cellsAt WalkCellsM WalkCells
    generalize ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs = W
    generalize MarkLaw x.mark x.lim c.ws = L
    generalize OldPart S x.wbase c.ws = O
    ac_rfl
  rw [e, MarkLaw] at h
  obtain ⟨g, hh, -⟩ := h
  rw [pure_sepConj] at hh
  exact hh.1.1 ▸ hh.1.2

theorem wpS_law [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {V : Tables2} {x : GoMArgs V} {A B R : SepProp} {bb S : BitVec 64}
    {c : St V} (h : x.lim.toNat ≤ c.ws.nst.wk.mark.toNat → wpS p Q E s (Satisfies (A ∗ B ∗ (cellsAt x bb S c ∗ R)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ (cellsAt x bb S c ∗ R))) := fun m hm => h (law_of_cells hm) m hm

def DeepOK [XHost] (V : Tables2) (dm dd : Nat) : Prop :=
  ∀ (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData), (goMC V dm true dd).args x t.noMem → (goMC V dm true dd).acc x t.noMem → StackOK dd t → dd < 2 ^ 64 →
    (dm ≤ dd ∧ dm ≤ t.regs.rsp.toBitVec.toNat) → t.regs.rsp.toBitVec.toNat % 16 = 8 → Wn.IsPlace x.pl → ∀ s, (cuts V dd x R ra t).pre .miss s → (cuts V dd x R ra t).mem .miss s s.dmem →
      Runs (Kraken.Labels.label! "inst_rev_go_d") s (Post V dm dd x R ra t)

end ConLecheX86.F2.Prove.Walk.GoN
