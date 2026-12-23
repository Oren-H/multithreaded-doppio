import ConLecheX86.F2.Prove.F9.ArmsBase2
import X86WP.Heap.Store
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells RecAt DeclAt CVAt LpsAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms

namespace ConLecheX86.F2.Prove.F9.Arms
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Arms

theorem hi32_toNat (w : BitVec 64) : ((w >>> (8 * 4)).setWidth 32).toNat = w.toNat / 2 ^ 32 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := w.isLt
  exact Nat.mod_eq_of_lt (by omega)

section Fresh

variable [XHost]

/-- A miss at the view IS the table's `declared = false`: `findV` is the overlay first and then the base's
`findH`, and `declared` is that `findH`'s `isSome`. -/
theorem declared_of_findV {st : Store} {V : EnvV} {n : Handle}
    (h : (V.findV st n).isSome = false) : V.base.declared st n = false := by
  unfold EnvV.findV at h
  split at h
  · exact absurd h (by simp)
  · exact h

theorem declared_of_decl {st st' : Store} {E : EnvT} {n : Handle} (hd : st'.decl = st.decl) :
    E.declared st' n = E.declared st n := by
  unfold EnvT.declared EnvT.findH Store.declOf
  rw [hd]

end Fresh

end ConLecheX86.F2.Prove.F9.Arms
