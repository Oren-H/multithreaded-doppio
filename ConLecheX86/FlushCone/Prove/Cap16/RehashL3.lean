import ConLecheX86.FlushCone.Prove.Cap16.RehashEntry
import ConLecheX86.FlushCone.Prove.Cap16.RehashWord
import ConLecheX86.FlushCone.Prove.Cap16.RehashForced

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Cap16

variable [XHost]

omit [XHost] in
/-- A level node: FIXED shape, no third key word, three words. -/
theorem level_facts {v : Node} (h1 : 16 ≤ tagOf v) (h2 : tagOf v ≤ 20) :
    genFixed v = true ∧ genW3 v = 0#64 ∧ v.words = 3 := by
  cases v with
  | e e => cases e <;> simp only [tagOf] at h1 <;> omega
  | l l => cases l <;> exact ⟨rfl, rfl, rfl⟩
  | ls us => simp only [tagOf] at h2; omega
  | n n => cases n <;> simp only [tagOf] at h2 <;> omega
  | s y => simp only [tagOf] at h2; omega
  | bs y => simp only [tagOf] at h2; omega

end ConLecheX86.Prove.Cap16
