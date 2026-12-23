import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.Prove.Store.Whole

open Kraken.X64

open ConLecheX86.Model X86WP.Heap SepProp

namespace ConLecheX86.Prove.Store

/-- The machine image of the whole store (second form). -/
structure WholeImg2 where
  img : StoreImg2
  g : GenImg
  bv : BvarImg

/-- The cells of the whole store, arena base `B` (`r15`), state block `S` (`r14`). -/
def WholeCells2 (B S : BitVec 64) (w : WholeImg2) : SepProp :=
  StoreCells2 B S w.img ∗ GenCells S w.g ∗ BvarCells S w.bv

/-- The image stands for the store, all four views (second form). -/
structure WholeOK2 (st : Store) (w : WholeImg2) : Prop where
  img : StoreImgOK2 st w.img
  gen : GenOKx st w.g
  pay : PayloadOK2 st w.img.us
  bv : BvarOK st w.bv

/-- What a function of the store guarantees about the image of the arena: old units kept, the arena only grows. -/
def WGrow2 (w w' : WholeImg2) : Prop := Grow2 w.img w'.img

theorem WGrow2.refl (w : WholeImg2) : WGrow2 w w := Grow2.refl _

theorem WGrow2.trans {a b c : WholeImg2} (h1 : WGrow2 a b) (h2 : WGrow2 b c) : WGrow2 a c := Grow2.trans h1 h2

/-- The access facts of the whole store (second form): the state block and the arena writable (`StoreAcc2`), T_GEN
and the bvar table writable. -/
def WholeAcc2 [X86WP.XHost] (B S : BitVec 64) (w : WholeImg2) : Prop :=
  StoreAcc2 B S w.img ∧ GenAcc w.g ∧ BvarAcc w.bv

theorem WholeOK2.wf {st : Store} {w : WholeImg2} (h : WholeOK2 st w) : st.WF := h.img.wf

end ConLecheX86.Prove.Store
