import ConLecheX86.Isa.LinkV2
import ConLecheX86.Isa.DomKeep
import ConLecheX86.Isa.LinkTopHeap
import ConLecheX86.Isa.FirstReturnV2

open Kraken.X64

namespace ConLecheX86.Engine

open ConLecheX86.Check
open X86WP X86WP.Mech X86WP.Heap

variable [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} {t : MachineData}

omit [Host] in
/-- A key of a memory that holds `bs` at `a` is `a + i` for some `i < |bs|`: two such memories of the same length
have the same keys. -/
theorem mem_At_len {bs bs' : List UInt8} {r p : BitVec 64} (hl : bs.length = bs'.length)
    (hp : p ∈ bs.At r) : p ∈ bs'.At r := by
  rw [mem_At_iff] at hp ⊢
  obtain ⟨i, hi, rfl⟩ := hp
  exact ⟨i, hl ▸ hi, rfl⟩

omit [Host] in
/-- A memory that holds no byte has no key. -/
theorem not_mem_At_nil {r p : BitVec 64} {bs : List UInt8} (hl : bs.length = 0) : ¬ p ∈ bs.At r := by
  rw [mem_At_iff]
  rintro ⟨i, hi, _⟩
  omega

end ConLecheX86.Engine
