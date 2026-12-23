import ConLecheX86.Prove.Store.Tables
import ConLecheX86.Prove.Store.BvarView
import ConLecheX86.Prove.Store.GenView
import ConLecheX86.Prove.Store.GenAcc
import ConLecheX86.Prove.Store.Acc

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Store

/-- The images of the store's other tables: the bvar table and T_GEN. -/
structure StoreTImg where
  bv : BvarImg
  gen : GenImg

variable [XHost]

theorem words32_noro (a : BitVec 64) (vs : List (BitVec 32)) : SepProp.NoRO (a ↦₃₂* vs) := by
  induction vs generalizing a with
  | nil => exact SepProp.NoRO.emp
  | cons v vs ih => exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)

theorem bvarCells_noro (S : BitVec 64) (b : BvarImg) : SepProp.NoRO (BvarCells S b) :=
  SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _) (words32_noro _ _)

theorem genCells_noro (S : BitVec 64) (g : GenImg) : SepProp.NoRO (GenCells S g) := by
  unfold GenCells
  repeat (first | exact SepProp.NoRO.pointsToWords64 _ _ | refine SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _) ?_)

/-- **The other tables of the store**, as one `Tables` view. -/
def storeT : Tables where
  Img := StoreTImg
  cells S i := BvarCells S i.bv ∗ GenCells S i.gen
  ok st img i := BvarOK st i.bv ∧ GenOK st i.gen ∧ PayloadOK st img.ws
  acc _ i := BvarAcc i.bv ∧ GenAcc i.gen
  noro S i := SepProp.NoRO.sepConj (bvarCells_noro S i.bv) (genCells_noro S i.gen)

theorem storeT_cells (S : BitVec 64) (i : StoreTImg) : storeT.cells S i = (BvarCells S i.bv ∗ GenCells S i.gen) :=
  rfl

theorem storeT_ok (st : Store) (img : StoreImg) (i : StoreTImg) :
    storeT.ok st img i = (BvarOK st i.bv ∧ GenOK st i.gen ∧ PayloadOK st img.ws) := rfl

theorem storeT_acc (S : BitVec 64) (i : StoreTImg) : storeT.acc S i = (BvarAcc i.bv ∧ GenAcc i.gen) := rfl

/-- **The hot makers keep the other tables.** -/
theorem storeT_keep : TablesKeep storeT where
  app := fun hmk hok _ hgr _ ⟨hb, hg, hp⟩ =>
    ⟨hb.of_mkApp hok.wf hmk, hg.of_intern_nonGen hok.wf rfl hmk, PayloadOK.of_intern_nonGen hp hok rfl hmk hgr⟩
  lam := fun hmk hok _ hgr _ ⟨hb, hg, hp⟩ =>
    ⟨hb.of_mkLam hok.wf hmk, hg.of_intern_nonGen hok.wf rfl hmk, PayloadOK.of_intern_nonGen hp hok rfl hmk hgr⟩
  pi := fun hmk hok _ hgr _ ⟨hb, hg, hp⟩ =>
    ⟨hb.of_mkForallE hok.wf hmk, hg.of_intern_nonGen hok.wf rfl hmk,
      PayloadOK.of_intern_nonGen hp hok rfl hmk hgr⟩

end ConLecheX86.Prove.Store
