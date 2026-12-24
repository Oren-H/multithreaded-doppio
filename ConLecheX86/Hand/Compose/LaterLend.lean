import ConLecheX86.Hand.Compose.LaterKept
import ConLecheX86.Hand.Compose.LpuLend

open Kraken.X64

open Kraken.X64
open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.Hand.Kept
open ConLecheX86.F2.Prove.Kept.MemoTable
open ConLecheX86.F2.Prove.View (KeptW irTailW)
open ConLecheX86.Model
open ConLecheX86.Prove.Walk (aWords StampsLe)
open ConLecheX86.Hand.Lp (DictOK LpInvU)
open ConLecheX86.Hand.Prove.Lpu (RCells tOff tWords)
open ConLecheX86.Hand.Prove.Lpu.Top (rOff RInv)
open ConLecheX86.Hand.Prove.Lpu2 (R2Cells d2Off c2Off sOff sWords)
open ConLecheX86.Hand.Prove.Lpu2.Top (RInv2)
open ConLecheX86.Hand.Lp (LpInv2)
open ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open ConLecheX86.Prove.View (oRuleB oRuleM oRuleS oLeqvB oLeqvM oLeqvS)

namespace ConLecheX86.Hand.Compose.LaterLend

/-- The kept tables' cells other than the walk's three, the table's tenant and the list, over the map: `keptRestU` with `irTailUL` for its last atom. -/
abbrev keptRestUL (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) : SepProp :=
  XCells S k.x ∗ PairCells S k.p ∗ LGCells S k.l ∗ LitCell S k.lr ∗ DCells S oRuleB oRuleM oRuleS k.rule ∗
    DCells S oLeqvB oLeqvM oLeqvS k.leqv ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) k.lsp ∗
    ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗
    k.lbvI.cells S ∗ T1MCells S k.t1m ∗ T2MCells S k.t2m ∗ LaterKept.irTailUL S k

theorem keptRestU_later (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) :
    LpuKept.keptRestU M S k = (keptRestUL M S k ∗ FrLater.cells S k.mem.fr.later) := by
  unfold LpuKept.keptRestU keptRestUL
  rw [LaterKept.irTailU_later]
  ac_rfl

section
variable [XHost] {L2 : Lim2} (O : ConLecheX86.F2.Prove.F9.IfaceWhole.Outer L2)

/-- The layout `g` with the walk's new generation and words, the tables' tenant's new image and another list of the questions asked later. -/
def gUL (g : ConLecheX86.F2.Prove.F9.IfaceWhole.DG O) (gen' : BitVec 32) (aws' : List (BitVec 64)) (f : FrLpu.Img) (l : FrLater.Img) : ConLecheX86.F2.Prove.F9.IfaceWhole.DG O :=
  LaterKept.gL O (LpuLend.gU O g gen' aws' f) l

/-- **It is a growth of the same state.** -/
theorem growsW_UL (σ : ConLecheX86.F2.Prove.F9.IfaceWhole.St L2) (g : ConLecheX86.F2.Prove.F9.IfaceWhole.DG O) (gen' : BitVec 32) (aws' : List (BitVec 64)) (f : FrLpu.Img) (l : FrLater.Img)
    (hl : aws'.length = g.w.kept.walk.length) (hs : FrLpu.Same g.w.kept.mem.fr.lpu f) (hq : ConLecheX86.Hand.Kept.FrLater.Same g.w.kept.mem.fr.later l) :
    ConLecheX86.F2.Prove.F9.IfaceWhole.GrowsW O σ g σ (gUL O g gen' aws' f l) :=
  ⟨ConLecheX86.Model.Store.Ext.refl _, List.prefix_refl _, rfl, rfl,
    ConLecheX86.Prove.F9.Arms.Whole.envGeom_refl _, Nat.le_refl _,
    fun _ _ => rfl, List.prefix_refl _, ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      (ConLecheX86.Hand.Compose.LpuKept.memSame_U hs).trans (LaterKept.memSame_L (k := LpuKept.keptU g.w.kept gen' aws' f) hq)⟩, rfl, rfl, rfl,
    ConLecheX86.F2.Prove.F9.IfaceWhole.newAtW_refl O g,
    O.grows_refl σ g.o, ConLecheX86.F2.Prove.F9.IfaceWhole.hotGeomW_refl _,
    ConLecheX86.F2.Prove.F9.IfaceWhole.fireNewW_of_off_eq O rfl,
    fun _ _ _ => rfl⟩

end

end ConLecheX86.Hand.Compose.LaterLend
