import ConLecheX86.F2.Prove.F1.PgViewC

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.PgView (LImg LKeepC LKeepC.refl LKeepC.trans LOKc LAccC LCellsC LCellsC_noRO LRo
  LRo_plain)
open ConLecheX86.F2.Prove.F1.PgView (RestFam lineFc)

namespace ConLecheX86.F2.Prove.F10.FrMainC16.TwinB

/-! ## The bases kept, and the keep -/

/-- **The three bases kept** from the call's image `wi` to the return's `wi'`: DECL's (`d.db`), BLOCK's (`d.bb`),
STRBUF's (`sbase`). -/
def BaseKeep (wi wi' : LImg) : Prop :=
  wi'.d.db = wi.d.db ∧ wi'.d.bb = wi.d.bb ∧ wi'.sbase = wi.sbase

theorem BaseKeep.refl (wi : LImg) : BaseKeep wi wi := ⟨rfl, rfl, rfl⟩

theorem BaseKeep.trans {a b c : LImg} (h1 : BaseKeep a b) (h2 : BaseKeep b c) : BaseKeep a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-- **The capped reader's keep with the bases**: `LKeepC` and `BaseKeep`. -/
def LKeepCB (wi wi' : LImg) : Prop := LKeepC wi wi' ∧ BaseKeep wi wi'

theorem LKeepCB.refl (wi : LImg) : LKeepCB wi wi := ⟨LKeepC.refl wi, BaseKeep.refl wi⟩

theorem LKeepCB.trans {a b c : LImg} (h1 : LKeepCB a b) (h2 : LKeepCB b c) : LKeepCB a c :=
  ⟨LKeepC.trans h1.1 h2.1, BaseKeep.trans h1.2 h2.2⟩

/-- **A step that keeps `LKeepC` and the bases**: the bases by `rfl` when the step's image is the earlier one with
other fields replaced. -/
theorem LKeepCB.transC {a b c : LImg} (h1 : LKeepCB a b) (h2 : LKeepC b c)
    (h3 : BaseKeep b c := by exact ⟨rfl, rfl, rfl⟩) : LKeepCB a c :=
  LKeepCB.trans h1 ⟨h2, h3⟩

/-- The `LKeepC` part. -/
theorem LKeepCB.toC {a b : LImg} (h : LKeepCB a b) : LKeepC a b := h.1

variable [XHost]

/-! ## The family -/

/-- **The family `lineFc cap` with the bases kept**: every field is `lineFc cap`'s but `keep`, which is `LKeepCB`. -/
def lineFcB (cap : Nat) : RestFam where
  Img := LImg
  d wi := wi.d
  cells := LCellsC cap
  ok _ p wi := LOKc cap p wi
  acc := LAccC cap
  keepE := fun hk he => ConLecheX86.F2.Prove.F1.PgView.LOKc.keepE hk he
  ro := LRo
  roPlain := LRo_plain
  noRO := LCellsC_noRO cap
  lit wi := wi.lit
  cellsR := ConLecheX86.F2.Prove.F1.PgView.LCellsCR cap
  cells_lit := ConLecheX86.F2.Prove.F1.PgView.LCellsC_lit cap
  keep := LKeepCB
  keep_refl := LKeepCB.refl
  keep_trans := LKeepCB.trans

theorem lineFcB_keep (cap : Nat) (wi wi' : LImg) : (lineFcB cap).keep wi wi' = LKeepCB wi wi' := rfl
theorem lineFcB_cells (cap : Nat) (S : BitVec 64) (wi : LImg) : (lineFcB cap).cells S wi = LCellsC cap S wi := rfl
theorem lineFcB_ok (cap : Nat) (pre : Array DeclH) (p : PState) (wi : LImg) :
    (lineFcB cap).ok pre p wi = LOKc cap p wi := rfl
theorem lineFcB_acc (cap : Nat) (S : BitVec 64) (wi : LImg) : (lineFcB cap).acc S wi = LAccC cap S wi := rfl
theorem lineFcB_ro (cap : Nat) : (lineFcB cap).ro = LRo := rfl

end ConLecheX86.F2.Prove.F10.FrMainC16.TwinB
