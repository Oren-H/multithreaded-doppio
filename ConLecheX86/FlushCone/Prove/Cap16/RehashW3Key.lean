import ConLecheX86.FlushCone.Prove.Cap16.RehashEdisp

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Exit (GiveUp GiveUpAt)

namespace ConLecheX86.Prove.Cap16

variable [XHost]

omit [XHost] in
/-- A node whose word 3 is key is of FIXED shape. -/
theorem key3_fixed {v : Node} (h : genKey3 v = true) : genFixed v = true := by
  cases v with
  | e e => cases e <;> simp_all [genKey3, genFixed]
  | l l => cases l <;> rfl
  | ls us => simp_all [genKey3]
  | n n => cases n <;> simp_all [genKey3, genFixed]
  | s y => simp_all [genKey3]
  | bs y => simp_all [genKey3]

omit [XHost] in
/-- The two names the dispatch sends to `cap_rehash__fix` with an empty third key word (tags 24 and 25): both
are of FIXED shape and take three words. -/
theorem name_facts {v : Node} (h : tagOf v = 24 ∨ tagOf v = 25) :
    genFixed v = true ∧ genW3 v = 0#64 ∧ v.words = 3 := by
  cases v with
  | e e => cases e <;> simp only [tagOf] at h <;> lia
  | l l => cases l <;> simp only [tagOf] at h <;> lia
  | ls us => simp only [tagOf] at h; lia
  | n n => cases n <;> simp only [tagOf] at h <;> first | lia | exact ⟨rfl, rfl, rfl⟩
  | s y => simp only [tagOf] at h; lia
  | bs y => simp only [tagOf] at h; lia

end ConLecheX86.Prove.Cap16
