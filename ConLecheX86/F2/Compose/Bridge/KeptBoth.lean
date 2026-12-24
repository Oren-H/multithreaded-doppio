import ConLecheX86.F2.Compose.Bridge.KeptDoor
import ConLecheX86.F2.Compose.Bridge.RfvKM
import ConLecheX86.F2.Prove.F11.TwoMemos

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model
open ConLecheX86.Prove.Walk (aWords StampsLe)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.View (KeptW)
open ConLecheX86.F2.Prove.F11 (T14Cells)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells)
open ConLecheX86.F2.Compose.Bridge.RangeTabK (keptOthersW walkW)
open ConLecheX86.F2.Compose.Bridge.KeptTblB (memRest)
open ConLecheX86.F2.Compose.Bridge.KeptNum (numOf setNum doorRest othersD others_split cells_numOf cells_setNum keptOK_setNum)

namespace ConLecheX86.F2.Compose.Bridge.KeptBoth

def setBoth (k : KeptW) (c : NumSt) (h : NumOK c) (g : BitVec 32) (ws : List (BitVec 64)) : KeptW := ConLecheX86.F2.Compose.Bridge.RfvK.keptOf (setNum k c h) g ws

def othersB (M : LMap) (S : BitVec 64) (k : KeptW) : SepProp :=
  keptOthersW M S k ∗ memRest S k.mem ∗ (doorRest S ∗ ConLecheX86.F2.Prove.Kept.MemoTable.tblCellsD S k.mem) ∗
    (((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 3840#64) ↦₆₄ k.irK48))

theorem cells_both (M : LMap) (S B : BitVec 64) (k : KeptW) :
    ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B k = (othersB M S k ∗ (T14Cells S k.gen k.wb k.walk ∗ (memRegion (S + 3920#64) 8 ∗ NumCells S (numOf k)))) := by
  rw [cells_numOf, others_split]
  unfold othersD othersB
  rw [show walkW S k = ((((S + 928#64) ↦₆₄ k.wb) ∗ ((S + 532#64) ↦₃₂ k.gen) ∗ (k.wb ↦₆₄* k.walk)) ∗ (((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 3840#64) ↦₆₄ k.irK48))) from rfl]
  unfold T14Cells
  generalize (S + 928#64) ↦₆₄ k.wb = B1
  generalize (S + 532#64) ↦₃₂ k.gen = B2
  generalize k.wb ↦₆₄* k.walk = B3
  generalize NumCells S (numOf k) = A2
  generalize keptOthersW M S k = A3
  generalize memRest S k.mem = A4
  generalize (doorRest S ∗ ConLecheX86.F2.Prove.Kept.MemoTable.tblCellsD S k.mem) = A5
  generalize memRegion (S + 3920#64) 8 = A7
  generalize (((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 3840#64) ↦₆₄ k.irK48)) = A6
  ac_rfl

theorem cells_setBoth (M : LMap) (S B : BitVec 64) (k : KeptW) (c : NumSt) (h : NumOK c) (g : BitVec 32) (ws : List (BitVec 64)) :
    ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B (setBoth k c h g ws) = (othersB M S k ∗ (T14Cells S g k.wb ws ∗ (memRegion (S + 3920#64) 8 ∗ NumCells S c))) := cells_both M S B (setBoth k c h g ws)

theorem keptOK_setBoth {M : LMap} {L2 : Lim2} {fe : EnvV} {img : ConLecheX86.Prove.Store.StoreImg2} {k : KeptW} {σ : RState}
    (hk : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ) (c : NumSt) (h : NumOK c) {g : BitVec 32} {ws : List (BitVec 64)} (hl : ws.length = aWords) (hs : StampsLe g ws) :
    ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img (setBoth k c h g ws) σ :=
  ConLecheX86.F2.Compose.Bridge.RfvKM.keptOK_walkM (keptOK_setNum hk c h) hl hs

theorem geom_setBoth (k : KeptW) (c : NumSt) (h : NumOK c) (g : BitVec 32) {ws : List (BitVec 64)} (hl : ws.length = k.walk.length) :
    ConLecheX86.F2.Prove.View.keptGeomW k (setBoth k c h g ws) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl _⟩

end ConLecheX86.F2.Compose.Bridge.KeptBoth
