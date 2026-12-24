import X86WP.Heap.Field
import ConLecheX86.Prove.Store.Views

namespace ConLecheX86.Prove.Kept

/-- The low half of a word. -/
abbrev lo32 (w : BitVec 64) : Nat := X86WP.Heap.fld w.toNat 0 32

/-- The high half of a word. -/
abbrev hi32 (w : BitVec 64) : Nat := X86WP.Heap.fld w.toNat 32 32

end ConLecheX86.Prove.Kept
