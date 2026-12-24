import ConLecheX86.F2.Prove.F10.PartTwinC
import ConLecheX86.F2.Prove.F1.PsView
import X86WP.Mech.Conseq
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F1.Apply ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.Twin (psLinesCT)

namespace ConLecheX86.F2.Prove.F1.PsLines2

/-- The level names' masks in the reader's own memory between two calls: they hold anything. -/
def MkRest (S : BitVec 64) : SepProp := ConLecheX86.Prove.F1.Apply.MaskScr S ∗ memRegion (S + 3112960#64) 20480

theorem MkRest_noRO (S : BitVec 64) : SepProp.NoRO (MkRest S) := .sepConj (.sepConj (.memRegion _ _) (.memRegion _ _)) (.memRegion _ _)

/-- The reader's own memory between two calls: the keys of the tables of number texts (4,096), of name ids (1,024) and of level lists
(1,024) are 0 but for the first of each, which the entry writes anew (a call on few lines leaves 1 there); their values, the names' images,
the saved words and the list buffer are arbitrary. -/
def RdKeys (S : BitVec 64) : SepProp :=
  memRegion (S + 2097152#64) 8 ∗ ((S + 2097160#64) ↦₆₄* List.replicate 4095 0#64) ∗ memRegion (S + 2129920#64) 32768 ∗
    memRegion (S + 2162688#64) 8 ∗ ((S + 2162696#64) ↦₆₄* List.replicate 1023 0#64) ∗ memRegion (S + 2195456#64) 8192 ∗
    memRegion (S + 2359296#64) 8 ∗ ((S + 2359304#64) ↦₆₄* List.replicate 1023 0#64) ∗ memRegion (S + 2392064#64) 8192 ∗
    memRegion (S + 2424832#64) 192

theorem RdKeys_noRO (S : BitVec 64) : SepProp.NoRO (RdKeys S) :=
  .sepConj (.memRegion _ _) (.sepConj (.pointsToWords64 _ _) (.sepConj (.memRegion _ _)
    (.sepConj (.memRegion _ _) (.sepConj (.pointsToWords64 _ _) (.sepConj (.memRegion _ _)
      (.sepConj (.memRegion _ _) (.sepConj (.pointsToWords64 _ _) (.sepConj (.memRegion _ _) (.memRegion _ _)))))))))

/-- **All of it, inside `ps_lines`**: the tables, the masks beside them, the two words of the line. -/
def RdTab (S : BitVec 64) : SepProp := RdKeys S ∗ MkRest S

theorem RdTab_noRO (S : BitVec 64) : SepProp.NoRO (RdTab S) := .sepConj (RdKeys_noRO S) (MkRest_noRO S)

/-- The access to that memory: two windows of the work region. -/
def RdKeysAcc [XHost] (S : BitVec 64) : Prop := WrOK (S + 2097152#64) 327872 ∧ WrOK (S + 3112960#64) 20480

/-- What the loops may touch besides the parse state's own memory: the tables, and the lists of the level names' masks (`NamAcc`), which are part of the ids' image. -/
def RdTabAcc [XHost] (S : BitVec 64) : Prop := RdKeysAcc S ∧ ConLecheX86.Prove.F1.Apply.NamAcc S

variable [XHost] {V : Tables2}

/-- The view `W` with the reader's own memory beside its cells. -/
def withTab (W : RestView) : RestView where
  Img := W.Img
  cells S wi := W.cells S wi ∗ RdTab S
  ok := W.ok
  acc S wi := W.acc S wi ∧ RdTabAcc S
  keepE := W.keepE
  ro := W.ro
  roPlain := W.roPlain
  noRO S wi := .sepConj (W.noRO S wi) (RdTab_noRO S)
  keep := W.keep
  keep_refl := W.keep_refl
  keep_trans := W.keep_trans

theorem PAcc_tab {W : RestView} {B S : BitVec 64} {q : PImg V (withTab W)} (h : PAcc V (withTab W) B S q) : RdTabAcc S := h.2.2.2.2

/-- An image over `withTab W` read over `W`. -/
def toW {W : RestView} (q : PImg V (withTab W)) : PImg V W := ⟨q.img, q.vi, q.ids, q.wi⟩

/-- An image over `W` read over `withTab W`. -/
def ofW {W : RestView} (q : PImg V W) : PImg V (withTab W) := ⟨q.img, q.vi, q.ids, q.wi⟩

theorem PCells_withTab {W : RestView} (B S : BitVec 64) (q : PImg V (withTab W)) :
    PCells V (withTab W) B S q = (PCells V W B S (toW q) ∗ RdTab S) := by
  show ((StoreCells2 B S q.img ∗ (V.cells S q.vi ∗ _)) ∗ (W.cells S q.wi ∗ RdTab S)) = _
  rw [← SepProp.sepConj_assoc]; rfl

end ConLecheX86.F2.Prove.F1.PsLines2
