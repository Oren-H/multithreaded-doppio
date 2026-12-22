module

public import ConLecheX86.M4a.NamesLink

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

/-- The names of a byte array literal's constants, in the order of `byteLitStored`. -/
def byteLitWk : List WkN :=
  [.natName, .natZeroName, .natSuccName, .byteArrayName, .byteArrayMkName, .arrayName, .arrayMkName, .uint8Name,
    .uint8OfNatName, .listName, .listNilName, .listConsName]

/-- **The twelve names found by their handles are stored.** -/
theorem byteLitStored_of_found {st : Store} {V : EnvV} {env : Env} (hV : EnvOKV st V env)
    (h : ∀ k ∈ byteLitWk, (V.findV st (V.wk.get k)).isSome = true) : byteLitStored env = true := by
  have hs : ∀ k ∈ byteLitWk, (env.find? k.name).isSome = true := fun k hk => by
    rw [← findV_isSome_iff hV (hV.wk k)]; exact h k hk
  rw [byteLitStored_iff]
  exact ⟨hs .natName (by simp [byteLitWk]), hs .natZeroName (by simp [byteLitWk]), hs .natSuccName (by simp [byteLitWk]),
    hs .byteArrayName (by simp [byteLitWk]), hs .byteArrayMkName (by simp [byteLitWk]), hs .arrayName (by simp [byteLitWk]),
    hs .arrayMkName (by simp [byteLitWk]), hs .uint8Name (by simp [byteLitWk]), hs .uint8OfNatName (by simp [byteLitWk]),
    hs .listName (by simp [byteLitWk]), hs .listNilName (by simp [byteLitWk]), hs .listConsName (by simp [byteLitWk])⟩

/-- A name found in the table is found at a view without overlay. -/
theorem findV_noOvl {st : Store} {V : EnvV} (ho : V.ovl = []) (n : Handle) : V.findV st n = V.base.findH st n := by
  unfold EnvV.findV
  rw [ho]; rfl

end ConLecheX86.Link
