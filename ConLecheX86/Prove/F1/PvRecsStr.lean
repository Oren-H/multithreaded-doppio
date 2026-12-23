import ConLecheX86.Prove.F1.PvRecs

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F1.PvRecs

/-- The two little-endian byte readings are the same function. -/
theorem bytesLE_eq_views (bs : List UInt8) : bytesLE bs = ConLecheX86.Prove.Store.bytesLE bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [show bytesLE (b :: bs) = b.toNat + 256 * bytesLE bs from rfl,
      show ConLecheX86.Prove.Store.bytesLE (b :: bs) = b.toNat + 256 * ConLecheX86.Prove.Store.bytesLE bs from rfl, ih]

theorem toList_loop_length (bs : ByteArray) :
    ∀ n i (r : List UInt8), bs.size - i = n → (ByteArray.toList.loop bs i r).length = r.length + (bs.size - i) := by
  intro n
  induction n with
  | zero =>
    intro i r hn
    rw [ByteArray.toList.loop]
    split
    · omega
    · simp only [List.length_reverse]; omega
  | succ n ih =>
    intro i r hn
    rw [ByteArray.toList.loop]
    split
    · rw [ih (i + 1) _ (by omega)]; simp only [List.length_cons]; omega
    · omega

theorem toList_length (bs : ByteArray) : bs.toList.length = bs.size := by
  simp only [ByteArray.toList]
  rw [toList_loop_length bs _ 0 [] rfl]; simp

end ConLecheX86.Prove.F1.PvRecs
