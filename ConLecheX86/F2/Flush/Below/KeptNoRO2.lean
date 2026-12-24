import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.Compose.TierNoRO

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Tier

theorem keptCellsW_noRO (S B : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) :
    SepProp.NoRO (ConLecheX86.F2.Prove.View.keptCellsW S B k) := by
  simp only [ConLecheX86.F2.Prove.View.keptCellsW, ConLecheX86.Prove.Kept.XCells, ConLecheX86.Prove.Kept.PairCells,
    ConLecheX86.Prove.Kept.DCells, ConLecheX86.Prove.Store.T1MCells, ConLecheX86.Prove.Store.T2MCells,
    ConLecheX86.Prove.Store.SideCells]
  repeat (first
    | exact ConLecheX86.Prove.View.x2Held_noRO _ _ _
    | exact SepProp.NoRO.pointsTo64 _ _
    | exact SepProp.NoRO.pointsTo32 _ _
    | exact SepProp.NoRO.pointsToWords64 _ _
    | exact ConLecheX86.Compose.Tier.noro_words32 _ _
    | exact ConLecheX86.Prove.Store.bitCells_noRO _ _
    | exact SepProp.NoRO.memRegion _ _
    | exact SepProp.NoRO.emp
    | exact SepProp.NoRO.pure _
    | with_reducible exact ConLecheX86.F2.Prove.Kept.MemoTable.tblAll_noro _ _
    | apply SepProp.NoRO.sepConj)

end ConLecheX86.F2.Compose.Tier

namespace ConLecheX86.F2.Prove.View

variable [XHost]

/-- **`keptGeom_acc`**: the kept tables keep their access facts over a knot call, T1M and T2M by the base and
`lg` that `keptGeomW` keeps, the kept memo field by `MemoTable.MemAcc.same`. -/
theorem law_keptGeom_acc {S B : BitVec 64} {a b : ConLecheX86.F2.Prove.View.KeptW}
    (hg : ConLecheX86.F2.Prove.View.keptGeomW a b) (hacc : ConLecheX86.F2.Prove.View.keptAccW S B a) :
    ConLecheX86.F2.Prove.View.keptAccW S B b := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20⟩ := hg
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := hacc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, a8, a9, ?_, ConLecheX86.F2.Prove.View.lbvAcc_of_base e15 a11, ?_, ?_, ?_⟩
  · rw [e1, e2]; exact a1
  · rw [(Prod.mk.inj e3).1, (Prod.mk.inj e3).2, e4]; exact a2
  · rw [e5, e6]; exact a3
  · rw [e7, e8]; exact a4
  · rw [e9, e10]; exact a5
  · rw [e11, e12]; exact a6
  · rw [e11, e12]; exact a7
  · rw [e13, e14]; exact a10
  · obtain ⟨e16, e16'⟩ := Prod.mk.inj e16
    show WrOK b.t1m.base (8 * 2 ^ b.t1m.lg) ∧ b.t1m.bbase = B - 268435456#64 ∧ WrOK b.t1m.bbase (4 * bitWords)
    rw [e16, e16', e17]; exact a12
  · show WrOK b.t2m.base (8 * 2 ^ b.t2m.lg)
    rw [e18, e19]; exact a13
  · exact ConLecheX86.F2.Prove.Kept.MemoTable.MemAcc.same e20 a14

end ConLecheX86.F2.Prove.View
