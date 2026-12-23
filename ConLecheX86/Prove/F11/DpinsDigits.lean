import ConLecheX86.Prove.F11.DpinsCallees

open Kraken.X64

open ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F11.Pins

/-- The ASCII byte of a decimal digit `d < 10`. -/
def digB (d : Nat) : BitVec 8 := BitVec.ofNat 8 (48 + d)

/-- The decimal digits of `n` as bytes, most significant first (`Nat.toDigits 10 n`). -/
def decBytes (n : Nat) : List (BitVec 8) := (Nat.toDigits 10 n).map (fun c => BitVec.ofNat 8 c.toNat)

/-- The byte of a digit character is `digB`. -/
theorem digitChar_byte {d : Nat} (h : d < 10) : BitVec.ofNat 8 (Nat.digitChar d).toNat = digB d := by
  rw [Nat.toNat_digitChar_of_lt_ten h]; rfl

theorem decBytes_lt {n : Nat} (h : n < 10) : decBytes n = [digB n] := by
  simp only [decBytes, Nat.toDigits_of_lt_base h, List.map_cons, List.map_nil, digitChar_byte h]

theorem decBytes_ge {n : Nat} (h : 10 ≤ n) : decBytes n = decBytes (n / 10) ++ [digB (n % 10)] := by
  simp only [decBytes, Nat.toDigits_of_base_le (by decide) h, List.map_append, List.map_cons, List.map_nil,
    digitChar_byte (Nat.mod_lt n (by decide))]

theorem decBytes_length_pos (n : Nat) : 1 ≤ (decBytes n).length := by
  simp only [decBytes, List.length_map]; exact Nat.length_toDigits_pos

theorem decBytes_length_le {n : Nat} (h : n < 2 ^ 32) : (decBytes n).length ≤ 10 := by
  simp only [decBytes, List.length_map]
  exact (Nat.length_toDigits_le_iff (by decide) (by decide)).2 (Nat.lt_of_lt_of_le h (by decide))

/-- The UTF-8 encoding of a one-byte character is its code. -/
theorem utf8Encode_ascii (l : List Char) (h : ∀ c ∈ l, c.val ≤ 127) :
    (l.utf8Encode.data.toList).map UInt8.toBitVec = l.map (fun c => BitVec.ofNat 8 c.toNat) := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have hc : c.utf8Size = 1 := Char.utf8Size_eq_one_iff.2 (h c (List.mem_cons_self ..))
    rw [List.utf8Encode_cons, ByteArray.toList_data_append, List.map_append,
      ih (fun d hd => h d (List.mem_cons_of_mem _ hd)), List.utf8Encode_singleton,
      String.utf8EncodeChar_eq_singleton hc, List.toList_data_toByteArray, List.map_cons, List.map_cons,
      List.map_nil, List.singleton_append]
    have hb : c.val.toUInt8.toBitVec = BitVec.ofNat 8 c.toNat := by
      apply BitVec.eq_of_toNat_eq
      rw [UInt8.toNat_toBitVec, UInt32.toNat_toUInt8, BitVec.toNat_ofNat]; rfl
    rw [hb]

/-- Every digit character of `Nat.toDigits 10 n` is ASCII. -/
theorem toDigits_ascii (n : Nat) : ∀ c ∈ Nat.toDigits 10 n, c.val ≤ 127 := by
  intro c hc
  have hd : c.isDigit = true := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hd
  have h2 := hd.2
  rw [UInt32.le_iff_toNat_le] at h2 ⊢
  exact Nat.le_trans h2 (by decide)

theorem strBytes_rec : strBytes "rec" = [0x72#8, 0x65#8, 0x63#8] := by
  decide

theorem strBytes_rec_n (n : Nat) : strBytes s!"rec_{n}" = [0x72#8, 0x65#8, 0x63#8, 0x5f#8] ++ decBytes n := by
  have e : s!"rec_{n}" = "rec_" ++ String.ofList (Nat.toDigits 10 n) := rfl
  have e2 : strBytes "rec_" = [0x72#8, 0x65#8, 0x63#8, 0x5f#8] := by decide
  rw [e, strBytes, utf8Bytes, String.toByteArray_append, ByteArray.toList_data_append, List.map_append]
  rw [show (List.map UInt8.toBitVec ("rec_" : String).toByteArray.data.toList) = [0x72#8, 0x65#8, 0x63#8, 0x5f#8]
    from e2]
  rw [String.toByteArray_ofList, utf8Encode_ascii _ (toDigits_ascii n)]
  rfl

end ConLecheX86.Prove.F11.Pins
