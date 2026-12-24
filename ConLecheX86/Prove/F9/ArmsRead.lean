import ConLecheX86.Prove.F9.ArmsBase
import X86WP.Heap.Store

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells RecAt DeclAt CVAt LpsAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms

namespace ConLecheX86.Prove.F9.Arms

theorem lo32_toNat (w : BitVec 64) : ((w >>> (8 * 0)).setWidth 32).toNat = w.toNat % 2 ^ 32 := by
  simp [BitVec.toNat_setWidth]

section Fresh

variable [XHost]

end Fresh

end ConLecheX86.Prove.F9.Arms
