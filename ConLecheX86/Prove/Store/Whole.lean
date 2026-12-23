import ConLecheX86.Prove.Store.GenView
import ConLecheX86.Prove.Store.BvarView
import ConLecheX86.Prove.Store.HotLemmas
import ConLecheX86.Prove.Store.Acc
import ConLecheX86.Prove.Store.GenAcc

open Kraken.X64

open ConLecheX86.Model X86WP.Heap SepProp

namespace ConLecheX86.Prove.Store

/-- The machine image of the whole store. -/
structure WholeImg where
  img : StoreImg
  g : GenImg
  bv : BvarImg

/-- The cells of the whole store, arena base `B` (`r15`), state block `S` (`r14`). -/
def WholeCells (B S : BitVec 64) (w : WholeImg) : SepProp :=
  StoreCells B S w.img ∗ GenCells S w.g ∗ BvarCells S w.bv

/-- The image stands for the store, all four views. -/
structure WholeOK (st : Store) (w : WholeImg) : Prop where
  img : StoreImgOK st w.img
  gen : GenOK st w.g
  pay : PayloadOK st w.img.ws
  bv : BvarOK st w.bv

/-- What a function of the store guarantees about the image of the arena: old words kept, the arena only grows. -/
def WGrow (w w' : WholeImg) : Prop := Grow w.img w'.img

theorem Grow.trans {a b c : StoreImg} (h1 : Grow a b) (h2 : Grow b c) : Grow a c :=
  ⟨h2.len.trans h1.len, fun j hj => (h2.old j (Nat.lt_of_lt_of_le hj h1.top)).trans (h1.old j hj),
    Nat.le_trans h1.top h2.top, by
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1.tabs
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2.tabs
      exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩⟩

theorem WGrow.refl (w : WholeImg) : WGrow w w := Grow.refl _

theorem WGrow.trans {a b c : WholeImg} (h1 : WGrow a b) (h2 : WGrow b c) : WGrow a c := Grow.trans h1 h2

/-- The access facts of the whole store: the state block and the arena
writable, the hot tables, T_GEN and the bvar table writable. -/
def WholeAcc [X86WP.XHost] (B S : BitVec 64) (w : WholeImg) : Prop :=
  StoreAcc B S w.img ∧ GenAcc w.g ∧ BvarAcc w.bv

theorem WholeOK.wf {st : Store} {w : WholeImg} (h : WholeOK st w) : st.WF := h.img.wf

end ConLecheX86.Prove.Store
