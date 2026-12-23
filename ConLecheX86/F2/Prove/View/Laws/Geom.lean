import ConLecheX86.F2.Prove.View.Whole

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept

namespace ConLecheX86.F2.Prove.View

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

end ConLecheX86.F2.Prove.View
