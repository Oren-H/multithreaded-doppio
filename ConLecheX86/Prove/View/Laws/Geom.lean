import ConLecheX86.Prove.View.Whole

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept

namespace ConLecheX86.Prove.View

variable [XHost]

/-- **`tGeom_acc`**: the store's other tables keep their access facts over a knot call. -/
theorem law_tGeom_acc {S : BitVec 64} {a b : StoreTImg} (hg : wTGeom a b) (hacc : wT.acc S a) :
    wT.acc S b := by
  obtain ⟨hbv, hgb, hgl⟩ := hg
  obtain ⟨hb, hgen⟩ := hacc
  refine ⟨?_, ?_⟩
  · show WrOK b.bv.base (4 * 65536)
    rw [hbv]; exact hb
  · show WrOK b.gen.base (8 * 2 ^ b.gen.lg)
    rw [hgb, hgl]; exact hgen

/-- **`keptGeom_acc`**: the kept tables keep their access facts over a knot call. -/
theorem law_keptGeom_acc {S B : BitVec 64} {a b : KeptW} (hg : keptGeomW a b) (hacc : keptAccW S B a) :
    keptAccW S B b := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ := hg
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hacc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, a8, a9, ?_, lbvAcc_of_base e15 a11⟩
  · rw [e1, e2]; exact a1
  · rw [e3, e4]; exact a2
  · rw [e5, e6]; exact a3
  · rw [e7, e8]; exact a4
  · rw [e9, e10]; exact a5
  · rw [e11, e12]; exact a6
  · rw [e11, e12]; exact a7
  · rw [e13, e14]; exact a10

end ConLecheX86.Prove.View
