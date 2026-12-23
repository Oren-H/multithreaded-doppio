import ConLecheX86.Prove.F11.NestN.NctxForms

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.Nest (nkCode)

namespace ConLecheX86.Prove.F11.NestN.Nctx

/-! ## The kind byte -/

/-- The low byte of a field kind's u32 code, by constructor. -/
theorem nkCode_mod256 (k : NestFieldKind) :
    nkCode k % 256 =
      match k with
      | .ordinary => 0
      | .recursive _ => 1
      | .reflexive _ => 2
      | .inProgress => 3
      | .nested _ => 4 := by
  cases k with
  | ordinary => rfl
  | recursive t => simp only [nkCode]; omega
  | reflexive t => simp only [nkCode]; omega
  | inProgress => rfl
  | nested r => cases r <;> rfl

/-- The byte the load produces is `nkCode k % 256`. -/
theorem nkCode_byte (k : NestFieldKind) :
    (BitVec.setWidth 8 (BitVec.ofNat 32 (nkCode k))).toNat = nkCode k % 256 := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : (256 : Nat) ∣ 2 ^ 32)]

/-- **The text's three comparisons ARE `NestFieldKind.flat`**: the kind byte is one of 0, 1, 2 exactly when the
kind is flat. -/
theorem nkCode_low_lt_three_iff_flat (k : NestFieldKind) :
    (nkCode k % 256 = 0 ∨ nkCode k % 256 = 1 ∨ nkCode k % 256 = 2) ↔ NestFieldKind.flat k = true := by
  rw [nkCode_mod256]
  cases k <;> simp [NestFieldKind.flat]

/-! ## The flattening bridge -/

/-- `List.all` over a flattened list is the two-level `all`. -/
theorem all_flatten_eq {α : Type _} (p : α → Bool) :
    ∀ (xss : List (List α)), xss.flatten.all p = xss.all (·.all p)
  | [] => rfl
  | xs :: rest => by
    simp only [List.flatten_cons, List.all_append, List.all_cons, all_flatten_eq p rest]

/-- **The model's three-level flat test over the machine's flat scan.** -/
theorem nestKindsFlat_flatten
    (outs : List (List (List NestFieldKind × Handle))) :
    nestKindsFlat (nestOutKinds outs) = outs.flatten.all (fun c => c.1.all NestFieldKind.flat) := by
  simp only [nestKindsFlat, nestOutKinds, all_flatten_eq, List.all_map, Function.comp_def]

/-- The answer `flatCode` over the machine's flat scan. -/
theorem flatCode_flatten (outs : List (List (List NestFieldKind × Handle))) :
    flatCode outs = if outs.flatten.all (fun c => c.1.all NestFieldKind.flat) then 1 else 0 := by
  rw [flatCode, nestKindsFlat_flatten]

/-- The scan's step: a prefix of the flat list is all-flat exactly when the prefix is and the next entry is. -/
theorem all_take_succ {α : Type _} (p : α → Bool) (xs : List α) (i : Nat) (hi : i < xs.length) :
    (xs.take (i + 1)).all p = ((xs.take i).all p && p xs[i]) := by
  rw [List.take_add_one, List.all_append]
  simp [List.getElem?_eq_getElem hi]

end ConLecheX86.Prove.F11.NestN.Nctx
