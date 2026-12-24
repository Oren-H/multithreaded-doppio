import ConLecheX86.Plain.F2.Prove.F1.PsLines2View
import ConLecheX86.Plain.F2.Prove.F1.PsLines6Kn

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F1.Apply ConLecheX86.F2.Prove.F1.PsView

namespace ConLecheX86.F2.Prove.F1.PsLines2

/-- The table of names' numbers between two calls: 4,096 keys, 4,096 lengths; what it says is true of the texts alone. -/
def KnRest (S : BitVec 64) : SepProp :=
  ∃∗ ks : List (BitVec 64), ∃∗ ns : List (BitVec 32), ⌜KnTab ks ns⌝ ∗ ((S + 2428928#64) ↦₆₄* ks) ∗ X86WP.Heap.pointsToWords32 (S + 2461696#64) ns

/-- The memory of the loops for lambda and arrow lines between two calls: 26 words and a multiplier, arbitrary, and the table. -/
def RdKt (S : BitVec 64) : SepProp :=
  memRegion (S + 2425240#64) 208 ∗ memRegion (S + 2425560#64) 8 ∗ KnRest S

/-- The words of the reader's loops: 152 bytes, arbitrary between two calls, and `RdKt`. (`RdKt` in front: a stretch of bytes in front, as in `RdTab`, and the
kernel, asked whether two views are the same, counts from one address to the other.) -/
def RdLoop (S : BitVec 64) : SepProp := RdKt S ∗ memRegion (S + 2425088#64) 152

theorem words32_noRO : ∀ (ns : List (BitVec 32)) (a : BitVec 64), SepProp.NoRO (X86WP.Heap.pointsToWords32 a ns)
  | [], _ => .emp
  | _ :: ns, _ => .sepConj (.pointsTo32 _ _) (words32_noRO ns _)

theorem RdLoop_noRO (S : BitVec 64) : SepProp.NoRO (RdLoop S) := by
  refine .sepConj (.sepConj (.memRegion _ _) (.sepConj (.memRegion _ _) ?_)) (.memRegion _ _)
  exact .sepExists fun _ => .sepExists fun _ => .sepConj (.pure _) (.sepConj (.pointsToWords64 _ _) (words32_noRO _ _))

/-- The access to those bytes. -/
def RdLoopAcc [XHost] (S : BitVec 64) : Prop :=
  WrOK (S + 2425088#64) 152 ∧ WrOK (S + 2425240#64) 208 ∧ WrOK (S + 2425560#64) 8 ∧ WrOK (S + 2428928#64) 49152

/-- **The reader's whole own memory**: the tables and the loop's words. -/
def RdMem (S : BitVec 64) : SepProp := RdTab S ∗ RdLoop S

variable [XHost] {V : Tables2}

/-- The view `W` with the loop's words beside its cells. -/
def withLoop (W : RestView) : RestView where
  Img := W.Img
  cells S wi := W.cells S wi ∗ RdLoop S
  ok := W.ok
  acc S wi := W.acc S wi ∧ RdLoopAcc S
  keepE := W.keepE
  ro := W.ro
  roPlain := W.roPlain
  noRO S wi := .sepConj (W.noRO S wi) (RdLoop_noRO S)
  keep := W.keep
  keep_refl := W.keep_refl
  keep_trans := W.keep_trans

/-- An image over `withLoop W` read over `W`. -/
def unLoop {W : RestView} (q : PImg V (withLoop W)) : PImg V W := ⟨q.img, q.vi, q.ids, q.wi⟩

theorem PCells_withLoop {W : RestView} (B S : BitVec 64) (q : PImg V (withLoop W)) :
    PCells V (withLoop W) B S q = (PCells V W B S (unLoop q) ∗ RdLoop S) := by
  show ((StoreCells2 B S q.img ∗ (V.cells S q.vi ∗ _)) ∗ (W.cells S q.wi ∗ RdLoop S)) = _
  rw [← SepProp.sepConj_assoc]; rfl

/-- The cells over both: the caller's cells and the reader's whole memory. -/
theorem PCells_withMem {W : RestView} (B S : BitVec 64) (q : PImg V (withTab (withLoop W))) :
    PCells V (withTab (withLoop W)) B S q = (PCells V W B S (unLoop (toW q)) ∗ RdMem S) := by
  rw [PCells_withTab, PCells_withLoop, RdMem, sepConj_assoc, sepConj_comm (RdLoop S)]

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
