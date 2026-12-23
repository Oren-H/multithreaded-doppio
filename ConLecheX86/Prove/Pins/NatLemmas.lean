-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.M6.Pins
import ConLeche.Verify.Scan.Proof.JsonParse

namespace ConLecheX86.Prove.Pins

open ConLecheX86.Model.Pins

theorem isDigit_eq_json (x : UInt8) : ConLecheX86.Model.Pins.isDigit x = ConLeche.Json.isDigit x := rfl

theorem digits_eq (acc : Nat) (xs : List UInt8) :
    digits acc xs = ((xs.takeWhile ConLeche.Json.isDigit).foldl (fun n d => 10 * n + (d.toNat - 0x30)) acc,
      xs.dropWhile ConLeche.Json.isDigit) := by
  induction xs generalizing acc with
  | nil => simp [digits]
  | cons x xs ih =>
    by_cases h : ConLeche.Json.isDigit x = true
    · simp only [digits, isDigit_eq_json, h, ↓reduceIte, ih, List.takeWhile_cons, List.dropWhile_cons,
        List.foldl_cons, Nat.mul_comm]
    · simp only [digits, isDigit_eq_json, h, Bool.false_eq_true, ↓reduceIte, List.takeWhile_cons,
        List.dropWhile_cons, List.foldl_nil]

theorem foldl_digits_ge (a : Nat) (ds : List UInt8) :
    a ≤ ds.foldl (fun n d => 10 * n + (d.toNat - 0x30)) a := by
  induction ds generalizing a with
  | nil => exact Nat.le_refl _
  | cons d ds ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (by omega) (ih _)

/-- A digit run that `parseInt` accepts and that reads 0 is the single byte `0`. -/
theorem parseInt_zero {r l' : List UInt8} (h : ConLeche.Json.parseInt r = some (0, l')) :
    ∃ ys, r = 0x30 :: ys ∧ l' = ys := by
  unfold ConLeche.Json.parseInt at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hv, hl⟩ := h
    match r, hc, hv, hl with
    | [], hc, _, _ => simp at hc
    | x :: xs, hc, hv, hl =>
      cases hx : ConLeche.Json.isDigit x with
      | false => simp [hx] at hc
      | true =>
        simp only [List.takeWhile_cons, hx, ↓reduceIte, List.isEmpty_cons, List.head?_cons,
          List.length_cons, Bool.false_or, Bool.and_eq_true, beq_iff_eq, Option.some.injEq, bne_iff_ne,
          ne_eq, Nat.add_eq_right, not_and, Decidable.not_not] at hc
        simp only [List.takeWhile_cons, hx, ↓reduceIte, ConLeche.Json.digitsValue, List.foldl_cons] at hv
        have hge := foldl_digits_ge (10 * 0 + (x.toNat - 0x30)) (xs.takeWhile ConLeche.Json.isDigit)
        by_cases h0 : x = 0x30
        · subst h0
          have hnil : xs.takeWhile ConLeche.Json.isDigit = [] := List.length_eq_zero_iff.mp (hc rfl)
          refine ⟨xs, rfl, ?_⟩
          rw [← hl, List.dropWhile_cons, hx]
          simp only [↓reduceIte]
          cases xs with
          | nil => rfl
          | cons y ys =>
            cases hy : ConLeche.Json.isDigit y with
            | true => simp [hy] at hnil
            | false => simp [hy]
        · exfalso
          have hx' : 48 ≤ x.toNat ∧ x.toNat ≤ 57 := by
            simp only [ConLeche.Json.isDigit, Bool.and_eq_true, decide_eq_true_eq,
              UInt8.le_iff_toNat_le] at hx
            exact hx
          have hne : x.toNat ≠ 48 := fun e => h0 (UInt8.toNat_inj.mp e)
          omega

/-- **con-leche's number reader and M6's `rdNat`**: a non-negative integer `v` that `parseNumber` reads is the
natural `rdNat` reads, with the same rest. -/
theorem rdNat_of_parse {l l' : List UInt8} {v : Nat}
    (h : ConLeche.Json.parseNumber l = some ((v : Int), l')) : ConLecheX86.Model.Pins.rdNat l = some (v, l') := by
  match l with
  | [] => simp [ConLeche.Json.parseNumber, ConLeche.Json.parseInt] at h
  | x :: xs =>
    by_cases hm : x = 0x2D
    · subst hm
      simp only [ConLeche.Json.parseNumber, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
      obtain ⟨n, r, hp, hn, hr⟩ := h
      have hn0 : n = 0 := by omega
      have hv0 : v = 0 := by omega
      subst hn0 hv0 hr
      obtain ⟨ys, rfl, rfl⟩ := parseInt_zero hp
      rfl
    · have hp : ConLeche.Json.parseInt (x :: xs) = some (v, l') := by
        have e : ConLeche.Json.parseNumber (x :: xs) =
            (ConLeche.Json.parseInt (x :: xs)).map fun (n, r) => ((n : Int), r) := by
          unfold ConLeche.Json.parseNumber
          split
          · rename_i r heq
            exact absurd (List.cons.inj heq).1 hm
          · rfl
        rw [e, Option.map_eq_some_iff] at h
        obtain ⟨⟨n, r⟩, hp, he⟩ := h
        simp only [Prod.mk.injEq, Int.natCast_inj] at he
        obtain ⟨rfl, rfl⟩ := he
        exact hp
      have h45 : (x == 45) = false := by simpa using hm
      by_cases h0 : x = 0x30
      · subst h0
        cases v with
        | zero =>
          obtain ⟨ys, hys, rfl⟩ := parseInt_zero hp
          cases hys
          rfl
        | succ v =>
          exfalso
          unfold ConLeche.Json.parseInt at hp
          dsimp only at hp
          split at hp
          · cases hp
          · rename_i hc
            simp only [Option.some.injEq, Prod.mk.injEq] at hp
            have hx : ConLeche.Json.isDigit 0x30 = true := by decide
            simp only [List.takeWhile_cons, hx, ↓reduceIte, List.isEmpty_cons, List.head?_cons,
              List.length_cons, Bool.false_or, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
              Nat.add_eq_right, Decidable.not_not, true_and] at hc
            have hnil : xs.takeWhile ConLeche.Json.isDigit = [] := List.length_eq_zero_iff.mp hc
            have := hp.1
            simp [hx, hnil, ConLeche.Json.digitsValue] at this
      · have h48 : (x == 48) = false := by simpa using h0
        unfold ConLeche.Json.parseInt at hp
        dsimp only at hp
        split at hp
        · cases hp
        · rename_i hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hp
          obtain ⟨hv, hl⟩ := hp
          have hx : ConLeche.Json.isDigit x = true := by
            cases hx : ConLeche.Json.isDigit x with
            | true => rfl
            | false => simp [hx] at hc
          simp only [rdNat, h45, h48, Bool.false_eq_true, ↓reduceIte, isDigit_eq_json, hx, digits_eq,
            Option.some.injEq, Prod.mk.injEq]
          rw [← hv, ← hl]
          simp only [ConLeche.Json.digitsValue, List.takeWhile_cons, hx, ↓reduceIte, List.foldl_cons,
            List.dropWhile_cons, Nat.mul_zero, Nat.zero_add, and_self]

end ConLecheX86.Prove.Pins
