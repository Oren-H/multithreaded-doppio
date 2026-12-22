module

public import ConLecheX86.M6.BuiltinLink
import all ConLecheX86.M6.BuiltinLink

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin

/-- Two well-known names with the same nonzero flag are the same. -/
theorem wkFlag_inj : ∀ j ∈ WkN.all, ∀ k ∈ WkN.all, wkFlag k ≠ 0 → wkFlag j = wkFlag k → j = k := by
  decide +kernel

/-- A well-known name is the first one of its name. -/
theorem wkN_find_name : ∀ k ∈ WkN.all, WkN.all.find? (fun j => j.name == k.name) = some k := by
  decide +kernel

/-- **A nonzero flag is the flag of one name only**: the name `n` has the flag of the well-known name `k` exactly when
it is `k`'s name. -/
theorem flagOf_eq_iff {k : WkN} (hk : wkFlag k ≠ 0) {n : Name} : flagOf n = wkFlag k ↔ n = k.name := by
  constructor
  · intro h
    unfold flagOf at h
    cases hf : WkN.all.find? (fun j => j.name == n) with
    | none => rw [hf] at h; exact absurd h.symm hk
    | some j =>
      rw [hf] at h
      have hj : j.name = n := by simpa using List.find?_some hf
      rw [← hj, wkFlag_inj j (List.mem_of_find?_eq_some hf) k (wkN_mem_all k) hk h]
  · rintro rfl
    unfold flagOf
    rw [wkN_find_name k (wkN_mem_all k)]

/-- Flag 23 is `ByteArray.size`'s only. -/
theorem flagOf_eq_23 {n : Name} : flagOf n = 23 ↔ n = byteArraySizeName :=
  flagOf_eq_iff (k := .byteArraySizeName) (by decide)

theorem flagOf_eq_24 {n : Name} : flagOf n = 24 ↔ n = byteArrayGetAsNatName :=
  flagOf_eq_iff (k := .byteArrayGetAsNatName) (by decide)

/-- Flag 25 is `UInt8.ofNat`'s only. -/
theorem flagOf_eq_25 {n : Name} : flagOf n = 25 ↔ n = uint8OfNatName :=
  flagOf_eq_iff (k := .uint8OfNatName) (by decide)

/-- Flag 26 is `String.ofList`'s only. -/
theorem flagOf_eq_26 {n : Name} : flagOf n = 26 ↔ n = stringOfListName :=
  flagOf_eq_iff (k := .stringOfListName) (by decide)

/-- Flag 27 is `Char.ofNat`'s only. -/
theorem flagOf_eq_27 {n : Name} : flagOf n = 27 ↔ n = charOfNatName :=
  flagOf_eq_iff (k := .charOfNatName) (by decide)

end ConLecheX86.Link
