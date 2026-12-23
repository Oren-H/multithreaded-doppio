import ConLecheX86.Prove.F1.PiObjBase
import ConLecheX86.Prove.F1.PiObjFrVal
import ConLecheX86.Prove.F1.PiObjFrNl
import ConLecheX86.Prove.F1.PiObjFrOl
import ConLecheX86.Prove.F1.PiObjFrClose

open Kraken.X64

open ConLeche ConLeche.Frontend

namespace ConLecheX86.Prove.F1.PiObj

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Obj ConLecheX86.Prove.F1.Desc
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest parseObjectRest parseNumber skipWs
  StringText ValueText)

/-! ## Lines -/

/-- No LF among the first `k` bytes: the line is those bytes and the line from `k` on. -/
theorem line_split {L : List (BitVec 8)} {k : Nat} (hk : k ≤ L.length) (h : 0x0A#8 ∉ L.take k) :
    line L = bytesU (L.take k) ++ line (L.drop k) := by
  have hne : ∀ j (hj : j < k), L[j]'(by omega) ≠ 0x0A#8 := by
    intro j hj he
    apply h
    rw [List.mem_iff_getElem]
    exact ⟨j, by simp; omega, by simp [List.getElem_take, he]⟩
  exact line_drop hk hne

/-- The rest after `n` bytes read from the cursor `c`. -/
theorem drop_line {L : List (BitVec 8)} {c n : Nat} (hn : n ≤ (L.drop c).length)
    (hnolf : 0x0A#8 ∉ (L.drop c).take n) : (line (L.drop c)).drop n = line (L.drop (c + n)) := by
  rw [NatList.line_drop_eq hn hnolf, NatList.drop_drop']

/-! ## con-leche's object reader, one member at a time -/

/-- An object's value. -/
theorem parseValue_obj (r : List UInt8) :
    parseValue (0x7B :: r) = (parseObjectRest r).map fun (kvs, r) => (.obj kvs, r) := by
  rw [parseValue.eq_def]
  simp

/-- The opening brace and the whitespace after it, when no `}` follows: the loop's start. -/
theorem contO_open {L : List (BitVec 8)} {c : Nat} (h0 : line L = 0x7B :: line (L.drop 1))
    (hws : skipWs (line (L.drop 1)) = line (L.drop c)) (hno : ∀ r, line (L.drop c) ≠ 0x7D :: r) :
    ContO L [] c := by
  intro ws rest h
  rw [h0, parseValue_obj, ConLeche.Json.parseObjectRest_open (by rw [hws]; exact hno), hws, h]
  rfl

/-- `{` then whitespace then `}`: the empty object. -/
theorem valueO_empty {L : List (BitVec 8)} {c : Nat} (h0 : line L = 0x7B :: line (L.drop 1))
    (hws : skipWs (line (L.drop 1)) = line (L.drop c))
    (hcl : line (L.drop c) = 0x7D :: line (L.drop (c + 1))) :
    parseValue (line L) = some (.obj [], line (L.drop (c + 1))) := by
  rw [h0, parseValue_obj, ConLeche.Json.parseObjectRest_close (by rw [hws]; exact hcl)]
  rfl

/-- A member's key (the string at `c`, read up to `c1`), whitespace, `:` at `c2`, whitespace up to `c3`: whatever
value con-leche reads at `c3`, the member is read. -/
theorem contA_member {L : List (BitVec 8)} {kvs : List (String × Json)} {c c1 c2 c3 : Nat} {l₁ : List UInt8}
    {key : String} (hO : ContO L kvs c) (hq : line (L.drop c) = 0x22 :: l₁)
    (hs : parseStringRest l₁ = some (key, line (L.drop c1)))
    (hws1 : skipWs (line (L.drop c1)) = line (L.drop c2))
    (hcol : line (L.drop c2) = 0x3A :: line (L.drop (c2 + 1)))
    (hws2 : skipWs (line (L.drop (c2 + 1))) = line (L.drop c3)) :
    ∀ v c4, parseValue (line (L.drop c3)) = some (v, line (L.drop c4)) → c3 ≤ c4 →
      ContA L (kvs ++ [(key, v)]) c4 := by
  intro v c4 hv _ ws rest h
  have h1 := ConLeche.Json.parseStringRest_length hs
  have h2 := ConLeche.Json.skipWs_length (line (L.drop c1))
  have h3 := ConLeche.Json.skipWs_length (line (L.drop (c2 + 1)))
  have h4 := ObjList.parseValue_shorter hv
  have hlc := congrArg List.length hcol
  rw [hws1] at h2
  rw [hws2] at h3
  simp only [List.length_cons] at hlc
  have hm : parseMembers (line (L.drop c)) = some ((key, v) :: ws, rest) := by
    rw [hq, ConLeche.Json.parseMembers_member hs (by rw [hws1]; exact hcol) (by rw [hws2]; exact hv) (by omega), h]
    rfl
  rw [hO _ _ hm]
  simp

/-- After a member: whitespace, `,` at `c5`, whitespace up to `c6`: the next member's start. -/
theorem contA_comma {L : List (BitVec 8)} {kvs : List (String × Json)} {c4 c5 c6 : Nat} (hA : ContA L kvs c4)
    (hws1 : skipWs (line (L.drop c4)) = line (L.drop c5))
    (hcomma : line (L.drop c5) = 0x2C :: line (L.drop (c5 + 1)))
    (hws2 : skipWs (line (L.drop (c5 + 1))) = line (L.drop c6)) : ContO L kvs c6 := by
  intro ws rest h
  apply hA
  rw [ConLeche.Json.parseAfterMember_comma (by rw [hws1]; exact hcomma), hws2, h]

/-- After a member: whitespace, `}` at `c5`: the object's end. -/
theorem contA_close {L : List (BitVec 8)} {kvs : List (String × Json)} {c4 c5 : Nat} (hA : ContA L kvs c4)
    (hws1 : skipWs (line (L.drop c4)) = line (L.drop c5))
    (hcl : line (L.drop c5) = 0x7D :: line (L.drop (c5 + 1))) :
    parseValue (line L) = some (.obj kvs, line (L.drop (c5 + 1))) := by
  have := hA [] _ (ConLeche.Json.parseAfterMember_close (by rw [hws1]; exact hcl))
  simpa using this

/-! ## What the callees read -/

/-- `pi_key`'s key at the cursor `c` (its `n` bytes a JSON string): con-leche's string reader takes it. -/
theorem key_str {L : List (BitVec 8)} {c n : Nat} {key : String} (hn : n ≤ (L.drop c).length)
    (hnolf : 0x0A#8 ∉ (L.drop c).take n) (hs : StringText (bytesU ((L.drop c).take n)) key) :
    ∃ l₁, line (L.drop c) = 0x22 :: l₁ ∧ parseStringRest l₁ = some (key, line (L.drop (c + n))) := by
  have e := line_split hn hnolf
  rw [NatList.drop_drop'] at e
  generalize hb : bytesU ((L.drop c).take n) = sb at hs e
  cases hs with
  | mk hsc =>
    rename_i body cs
    refine ⟨body ++ 0x22 :: line (L.drop (c + n)), ?_, ConLeche.Json.parseStringRest_complete hsc _⟩
    rw [e]
    simp

/-- `ps_nat`'s number at the cursor `c`: con-leche's value reader reads it. -/
theorem nat_value {L : List (BitVec 8)} {c n v : Nat} (hn : n ≤ (L.drop c).length)
    (hnolf : 0x0A#8 ∉ (L.drop c).take n)
    (h : parseNumber (line (L.drop c)) = some ((v : Int), (line (L.drop c)).drop n)) :
    parseValue (line (L.drop c)) = some (.num (v : Int), line (L.drop (c + n))) := by
  rw [drop_line hn hnolf] at h
  exact (NatList.parseValue_of_number h).1

/-- `pi_bool`'s literal at the cursor `c`: con-leche's value reader reads it. -/
theorem bool_value {L : List (BitVec 8)} {c n : Nat} {b : Bool} (hn : n ≤ (L.drop c).length)
    (hnolf : 0x0A#8 ∉ (L.drop c).take n) (h : ValueText (bytesU ((L.drop c).take n)) (.bool b)) :
    parseValue (line (L.drop c)) = some (.bool b, line (L.drop (c + n))) := by
  have e := line_split hn hnolf
  rw [NatList.drop_drop'] at e
  generalize hb : bytesU ((L.drop c).take n) = sb at h e
  rw [e]
  generalize hj : (Json.bool b) = jb at h
  cases h with
  | true =>
    cases hj
    rw [parseValue.eq_def]
    simp [ConLeche.Json.literal]
  | false =>
    cases hj
    rw [parseValue.eq_def]
    simp [ConLeche.Json.literal]
  | _ => cases hj

/-! ## The seen bits on the machine -/

theorem ost_lt {x : OArgs} {kvs : List (String × Json)} {sn : Nat} {cc : Cells} (h : OSt x kvs sn cc) :
    sn < 2 ^ 32 := by
  obtain ⟨seen, _, _, hs⟩ := h.dec
  rw [← hs]; exact seen.toNat_lt

theorem test_bit {sn j : Nat} (hsn : sn < 2 ^ 32) (hj : j < 32) :
    (BitVec.ofNat 64 sn &&& BitVec.ofNat 64 (2 ^ j) = 0#64) ↔ sn.testBit j = false := by
  have h2 : 2 ^ j < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hj
  rw [← and_two_pow_eq_zero]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at this
    rwa [Nat.mod_eq_of_lt (by omega : sn < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 2 ^ j < 2 ^ 64)] at this
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : sn < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 2 ^ j < 2 ^ 64), h]

theorem or_bit {sn j : Nat} (hsn : sn < 2 ^ 32) (hj : j < 32) :
    BitVec.ofNat 64 sn ||| BitVec.ofNat 64 (2 ^ j) = BitVec.ofNat 64 (sn ||| 2 ^ j) := by
  have h2 : 2 ^ j < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hj
  have h3 : sn ||| 2 ^ j < 2 ^ 32 := Nat.or_lt_two_pow hsn h2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : sn < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 2 ^ j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : sn ||| 2 ^ j < 2 ^ 64)]

/-- The close's check of the required bits, as numbers. -/
theorem hreq_of {sn req : Nat} (hsn : sn < 2 ^ 64) (hreq : req < 2 ^ 64)
    (h : BitVec.ofNat 64 sn &&& BitVec.ofNat 64 req = BitVec.ofNat 64 req) : sn &&& req = req := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at this
  rwa [Nat.mod_eq_of_lt hsn, Nat.mod_eq_of_lt hreq] at this

/-! ## The descriptor rows' words -/

theorem rowsW_length (k : Nat) : (rowsW k).length = 4 * (tabOf k).m := by
  simp only [rowsW, List.length_drop, descWords_length]; omega

private theorem flat_get : ∀ (rs : List Row) (j i : Nat), j < rs.length → i < 4 →
    (rs.flatMap rowWords).getD (4 * j + i) 0#64 = (rowWords (rs.getD j row0)).getD i 0#64
  | [], _, _, h, _ => absurd h (by simp)
  | r :: rs, 0, i, _, hi => by
    have hl : (rowWords r).length = 4 := rfl
    simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega : i < (rowWords r).length), List.getElem?_cons_zero, Option.getD_some]
  | r :: rs, j + 1, i, hj, hi => by
    have hl : (rowWords r).length = 4 := rfl
    have ih := flat_get rs j i (by simp at hj; omega) hi
    simp only [List.flatMap_cons, List.getD_eq_getElem?_getD] at ih ⊢
    rw [List.getElem?_append_right (by omega), hl, show 4 * (j + 1) + i - 4 = 4 * j + i by omega, ih]
    simp

theorem rowsW_get2 (k : Nat) {j : Nat} (hj : j < (tabOf k).m) :
    (rowsW k).getD (4 * j + 2) 0#64 = BitVec.ofNat 64 ((rowOf k j).bit + 2 ^ 32 * (rowOf k j).vk +
      2 ^ 40 * (rowOf k j).off + 2 ^ 48 * (rowOf k j).sub) := by
  have e : rowsW k = (tabOf k).rows.flatMap rowWords := by
    simp [rowsW, descWords, tabWords]
  rw [e, flat_get _ j 2 (by rw [tabOf_m]; exact hj) (by decide)]
  simp [rowWords, rowOf]

/-- The bit, the low 32 bits of word 2. -/
theorem row_bit {bit vk off sub : Nat} (hb : bit < 2 ^ 32) (hv : vk < 256) (ho : off < 256) (hs : sub < 256) :
    (BitVec.ofNat 64 (bit + 2 ^ 32 * vk + 2 ^ 40 * off + 2 ^ 48 * sub)).setWidth 32 = BitVec.ofNat 32 bit := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- Byte 4 of word 2, the value kind. -/
theorem row_vk {bit vk off sub : Nat} (hb : bit < 2 ^ 32) (hv : vk < 256) (ho : off < 256) (hs : sub < 256) :
    ((BitVec.ofNat 64 (bit + 2 ^ 32 * vk + 2 ^ 40 * off + 2 ^ 48 * sub)) >>> 32).setWidth 8 = BitVec.ofNat 8 vk := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- Byte 5 of word 2, the offset. -/
theorem row_off {bit vk off sub : Nat} (hb : bit < 2 ^ 32) (hv : vk < 256) (ho : off < 256) (hs : sub < 256) :
    ((BitVec.ofNat 64 (bit + 2 ^ 32 * vk + 2 ^ 40 * off + 2 ^ 48 * sub)) >>> 40).setWidth 8 =
      BitVec.ofNat 8 off := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- Byte 6 of word 2, the element kind. -/
theorem row_sub {bit vk off sub : Nat} (hb : bit < 2 ^ 32) (hv : vk < 256) (ho : off < 256) (hs : sub < 256) :
    ((BitVec.ofNat 64 (bit + 2 ^ 32 * vk + 2 ^ 40 * off + 2 ^ 48 * sub)) >>> 48).setWidth 8 =
      BitVec.ofNat 8 sub := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-! ## The cells after a store -/

theorem areaOf_setW (k : Nat) (c : Cells) (i : Nat) (v : BitVec 64) :
    areaOf k (setW k c i v) = { areaOf k c with W := (areaOf k c).W.set i v } := by
  unfold setW areaOf
  by_cases h : k = 4 <;> simp [h]

theorem setW_LA (k : Nat) (c : Cells) (i : Nat) (v : BitVec 64) : (setW k c i v).LA = c.LA := by
  unfold setW; split <;> rfl

theorem setW_fuel (k : Nat) (c : Cells) (i : Nat) (v : BitVec 64) : (setW k c i v).fuel = c.fuel := by
  unfold setW; split <;> rfl

/-- A store at a word in the exception keeps an area. -/
private theorem keep_set {A : Area} {i : Nat} {v : BitVec 64} {X : Nat → Prop} (hx : X i) :
    A.Keep { A with W := A.W.set i v } X := by
  refine ⟨rfl, List.length_set .., Nat.le_refl _, fun j _ hnx => ?_⟩
  have hne : i ≠ j := fun e => hnx (e ▸ hx)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

/-- A store at a word of the block keeps the cells in `Tr`'s sense. -/
theorem tr_setW {k o : Nat} {c : Cells} {i : Nat} {v : BitVec 64} (hi : o ≤ i ∧ i < o + blockWords k) :
    Tr k o c (setW k c i v) := by
  unfold Tr setW
  by_cases h : k = 4
  · subst h
    simp only [↓reduceIte]
    exact ⟨rfl, Area.Keep.refl _ _, Area.Keep.refl _ _, keep_set hi, (setW_fuel 4 c i v) ▸ Nat.le_refl _⟩
  · simp only [h, ↓reduceIte]
    exact ⟨rfl, Area.Keep.refl _ _, keep_set hi, Area.Keep.refl _ _, (setW_fuel k c i v) ▸ Nat.le_refl _⟩

theorem ok_setW {k : Nat} {c : Cells} {i : Nat} {v : BitVec 64} (h : c.OK) : (setW k c i v).OK := by
  obtain ⟨hL, hI, hR⟩ := h
  unfold setW
  split
  · exact ⟨hL, hI, by simpa [Area.OK] using hR⟩
  · exact ⟨hL, by simpa [Area.OK] using hI, hR⟩

/-- The cells keep their bases, capacities and tops (the reader's access facts depend on these only). -/
theorem keep_setW {k : Nat} {c : Cells} {i : Nat} {v : BitVec 64} :
    (setW k c i v).LA = c.LA ∧ (setW k c i v).IA.b = c.IA.b ∧ (setW k c i v).IA.W.length = c.IA.W.length ∧
      (setW k c i v).IA.n = c.IA.n ∧ (setW k c i v).RA.b = c.RA.b ∧
      (setW k c i v).RA.W.length = c.RA.W.length ∧ (setW k c i v).RA.n = c.RA.n := by
  unfold setW
  split <;> simp

/-! ## The loop's facts -/

/-- The loop's facts before the first member. -/
theorem ost_nil (x : OArgs) (hok : x.c.OK) : OSt x [] 0 x.c := by
  exact ⟨⟨0, (kindOf x.k).init, rfl, rfl⟩, Members.nil _ _ _ _, Tr.refl _ _ _, hok, fun _ => rfl, fun _ => rfl, fst_nil x⟩

/-- The kind's area after `Tr`: the top not lower, the base and the capacity kept. -/
private theorem tr_area {k o : Nat} {c c' : Cells} (h : Tr k o c c') :
    (areaOf k c).n ≤ (areaOf k c').n ∧ (areaOf k c').b = (areaOf k c).b ∧
      (areaOf k c').W.length = (areaOf k c).W.length := by
  obtain ⟨_, _, hI, hR, _⟩ := h
  unfold areaOf
  by_cases h4 : k = 4
  · simp only [h4, ↓reduceIte] at hR ⊢; exact ⟨hR.2.2.1, hR.1, hR.2.1⟩
  · simp only [h4, ↓reduceIte] at hI ⊢; exact ⟨hI.2.2.1, hI.1, hI.2.1⟩

private theorem area_ok {k : Nat} {c : Cells} (h : c.OK) :
    (areaOf k c).n ≤ (areaOf k c).W.length ∧ (areaOf k c).b.toNat + 8 * (areaOf k c).W.length < 2 ^ 64 := by
  unfold areaOf; split
  · exact h.2.2
  · exact h.2.1

private theorem bw_pos {k : Nat} (h1 : 1 ≤ k) (h5 : k ≤ 5) : 1 ≤ blockWords k := by
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide

/-- `ost_step` with the block's words changed only above the block allowed. -/
private theorem ost_step' {x : OArgs} {kvs : List (String × Json)} {sn : Nat} {cc cc' : Cells} {j : Nat}
    {key : String} {v : Json} (hk1 : 1 ≤ x.k) (hk5 : x.k ≤ 5) (h : OSt x kvs sn cc) (hj : j < (tabOf x.k).m)
    (hkey : Key.ofString key = keyOf x.k j) (hfree : sn.testBit j = false)
    (hv : ValAt x.k cc' (rowOf x.k j) x.ob v) (htr : Tr x.k x.ob cc cc') (hok : cc'.OK)
    (ht1 : x.k ≠ 5 → (areaOf x.k cc').n = (areaOf x.k cc).n) (ht2 : x.k = 4 → cc'.IA.n = cc.IA.n)
    (hw : ∀ i, i < x.ob + blockWords x.k → (∀ i0, i0 < width (rowOf x.k j) → i ≠ x.ob + (rowOf x.k j).off + i0) →
      ∀ d, (areaOf x.k cc').W.getD i d = (areaOf x.k cc).W.getD i d) (hfr : FSt x (sn ||| 2 ^ j) cc') :
    OSt x (kvs ++ [(key, v)]) (sn ||| 2 ^ j) cc' := by
  obtain ⟨seen, st, hdec, hsn⟩ := h.dec
  subst hsn
  obtain ⟨seen', st', hdec', hs'⟩ := dec_step hk1 hk5 hdec hj hkey hfree (valAt_shape hv)
  have hm' : Members x.k cc' x.ob seen.toNat kvs := by
    refine members_frame hk1 hk5 h.mem h.ok htr (fun j' hj' hs i hi d => ?_)
    have hne : j ≠ j' := by intro e; subst e; rw [hfree] at hs; cases hs
    obtain ⟨-, -, -, -, hw', -⟩ := rows_ok x.k hk1 hk5 j' hj'
    have hdisj := rows_disj x.k hk1 hk5 hj hj' hne
    exact hw _ (by omega) (fun i0 hi0 => by omega) d
  exact ⟨⟨seen', st', hdec', hs'⟩, Members.snoc hm' hj hkey hv, Tr.trans h.tr htr, hok,
    fun h5 => (ht1 h5).trans (h.top1 h5), fun h4 => (ht2 h4).trans (h.top2 h4), hfr⟩

theorem ost_step {x : OArgs} {kvs : List (String × Json)} {sn : Nat} {cc cc' : Cells} {j : Nat} {key : String}
    {v : Json} (hk1 : 1 ≤ x.k) (hk5 : x.k ≤ 5) (h : OSt x kvs sn cc) (hj : j < (tabOf x.k).m)
    (hkey : Key.ofString key = keyOf x.k j) (hfree : sn.testBit j = false)
    (hv : ValAt x.k cc' (rowOf x.k j) x.ob v) (htr : Tr x.k x.ob cc cc') (hok : cc'.OK)
    (ht1 : x.k ≠ 5 → (areaOf x.k cc').n = (areaOf x.k cc).n) (ht2 : x.k = 4 → cc'.IA.n = cc.IA.n)
    (hw : ∀ i d, (∀ i0, i0 < width (rowOf x.k j) → i ≠ x.ob + (rowOf x.k j).off + i0) →
      (areaOf x.k cc').W.getD i d = (areaOf x.k cc).W.getD i d) (hfr : FSt x (sn ||| 2 ^ j) cc') :
    OSt x (kvs ++ [(key, v)]) (sn ||| 2 ^ j) cc' := by
  exact ost_step' hk1 hk5 h hj hkey hfree hv htr hok ht1 ht2 (fun i _ hn d => hw i d hn) hfr

/-- A NAT member, stored at its row's word. -/
theorem ost_nat {x : OArgs} {kvs : List (String × Json)} {sn : Nat} {cc : Cells} {j : Nat} {key : String}
    (hk1 : 1 ≤ x.k) (hk5 : x.k ≤ 5) (hob : x.ob + blockWords x.k ≤ (areaOf x.k x.c).n) (h : OSt x kvs sn cc)
    (hj : j < (tabOf x.k).m) (hkey : Key.ofString key = keyOf x.k j) (hfree : sn.testBit j = false)
    (hvk : (rowOf x.k j).vk = 1) (n : Nat) (hn : n < 2 ^ 64) :
    OSt x (kvs ++ [(key, .num (n : Int))]) (sn ||| 2 ^ j)
      (setW x.k cc (x.ob + (rowOf x.k j).off) (BitVec.ofNat 64 n)) := by
  obtain ⟨-, -, -, hoff1, hwd, -, -, -, -⟩ := rows_ok x.k hk1 hk5 j hj
  have hwidth : width (rowOf x.k j) = 1 := by simp [width, hvk]
  obtain ⟨hn0, -, -⟩ := tr_area h.tr
  obtain ⟨hnl, -⟩ := area_ok (k := x.k) h.ok
  have hi : x.ob + (rowOf x.k j).off < (areaOf x.k cc).W.length := by omega
  refine ost_step hk1 hk5 h hj hkey hfree ?_ (tr_setW ⟨by omega, by omega⟩) (ok_setW h.ok) ?_ ?_ ?_
    (fst_val hk1 hk5 hob h.tr h.ok h.fr hj hfree (by omega) _)
  · unfold ValAt
    rw [ite_eq_left hvk]
    refine ⟨n, rfl, ?_⟩
    rw [areaOf_setW]
    simp only [wn, List.getD_eq_getElem?_getD, List.getElem?_set_self hi, Option.getD_some, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hn
  · intro _; rw [areaOf_setW]
  · intro _; exact keep_setW.2.2.2.1
  · intro i d hne
    rw [areaOf_setW]
    have : x.ob + (rowOf x.k j).off ≠ i := fun e => hne 0 (by omega) (by omega)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne this]

/-- A BOOL member, stored at its row's word. -/
theorem ost_bool {x : OArgs} {kvs : List (String × Json)} {sn : Nat} {cc : Cells} {j : Nat} {key : String}
    (hk1 : 1 ≤ x.k) (hk5 : x.k ≤ 5) (hob : x.ob + blockWords x.k ≤ (areaOf x.k x.c).n) (h : OSt x kvs sn cc)
    (hj : j < (tabOf x.k).m) (hkey : Key.ofString key = keyOf x.k j) (hfree : sn.testBit j = false)
    (hvk : (rowOf x.k j).vk = 2) (b : Bool) :
    OSt x (kvs ++ [(key, .bool b)]) (sn ||| 2 ^ j)
      (setW x.k cc (x.ob + (rowOf x.k j).off) (BitVec.ofNat 64 b.toNat)) := by
  obtain ⟨-, -, -, hoff1, hwd, -, -, -, -⟩ := rows_ok x.k hk1 hk5 j hj
  have hwidth : width (rowOf x.k j) = 1 := by simp [width, hvk]
  obtain ⟨hn0, -, -⟩ := tr_area h.tr
  obtain ⟨hnl, -⟩ := area_ok (k := x.k) h.ok
  have hi : x.ob + (rowOf x.k j).off < (areaOf x.k cc).W.length := by omega
  refine ost_step hk1 hk5 h hj hkey hfree ?_ (tr_setW ⟨by omega, by omega⟩) (ok_setW h.ok) ?_ ?_ ?_
    (fst_val hk1 hk5 hob h.tr h.ok h.fr hj hfree (by omega) _)
  · unfold ValAt
    rw [ite_eq_right (by omega), ite_eq_left hvk]
    refine ⟨b, rfl, ?_⟩
    rw [areaOf_setW]
    simp only [wn, List.getD_eq_getElem?_getD, List.getElem?_set_self hi, Option.getD_some, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by cases b <;> decide)
  · intro _; rw [areaOf_setW]
  · intro _; exact keep_setW.2.2.2.1
  · intro i d hne
    rw [areaOf_setW]
    have : x.ob + (rowOf x.k j).off ≠ i := fun e => hne 0 (by omega) (by omega)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne this]

private theorem put_lo {LW : List (BitVec 64)} {top j : Nat} {xs : List Nat} (htop : top ≤ LW.length)
    (hj : j < top) (d : BitVec 64) : (NatList.put LW top xs).getD j d = LW.getD j d := by
  simp only [NatList.put, List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_take]
  simp [hj]

private theorem put_mid {LW : List (BitVec 64)} {top j : Nat} {xs : List Nat} (htop : top ≤ LW.length)
    (hj : j < xs.length) : (NatList.put LW top xs).getD (top + j) 0#64 = BitVec.ofNat 64 xs[j] := by
  simp only [NatList.put, List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by simp; omega)]
  simp [Nat.min_eq_left htop, List.getElem?_eq_getElem hj]

private theorem nl_facts {k : Nat} {c : Cells} {i : Nat} {xs : List Nat} {f : BitVec 64}
    (hi : i + 1 < (areaOf k c).W.length) :
    (areaOf k (nlCells k c i xs f)).n = (areaOf k c).n ∧
    (areaOf k (nlCells k c i xs f)).W.length = (areaOf k c).W.length ∧
    (areaOf k (nlCells k c i xs f)).b = (areaOf k c).b ∧
    (∀ d, (areaOf k (nlCells k c i xs f)).W.getD i d = c.LA.b + BitVec.ofNat 64 (8 * c.LA.n)) ∧
    (∀ d, (areaOf k (nlCells k c i xs f)).W.getD (i + 1) d = BitVec.ofNat 64 xs.length) ∧
    (∀ i', i' ≠ i → i' ≠ i + 1 → ∀ d,
      (areaOf k (nlCells k c i xs f)).W.getD i' d = (areaOf k c).W.getD i' d) := by
  have e : areaOf k (nlCells k c i xs f) = areaOf k (setW k (setW k c i (c.LA.b + BitVec.ofNat 64 (8 * c.LA.n)))
      (i + 1) (BitVec.ofNat 64 xs.length)) := rfl
  rw [e, areaOf_setW, areaOf_setW]
  refine ⟨rfl, by simp, rfl, fun d => ?_, fun d => ?_, fun i' h1 h2 d => ?_⟩
  · simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]; rfl
  · simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_set_self (by simp; omega)]; rfl
  · simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_set_ne (Ne.symm h2), List.getElem?_set_ne (Ne.symm h1)]

private theorem nl_IA_n {k : Nat} {c : Cells} {i : Nat} {xs : List Nat} {f : BitVec 64} :
    (nlCells k c i xs f).IA.n = c.IA.n := by
  show (setW k (setW k c i _) (i + 1) _).IA.n = c.IA.n
  rw [keep_setW.2.2.2.1, keep_setW.2.2.2.1]

private theorem nl_tr {k o : Nat} {c : Cells} {i : Nat} {xs : List Nat} {f : BitVec 64}
    (hi : o ≤ i ∧ i + 1 < o + blockWords k) (hroom : c.LA.n + xs.length ≤ c.LA.W.length)
    (hf : f.toNat ≤ c.fuel.toNat) :
    Tr k o c (nlCells k c i xs f) := by
  refine Tr.trans (Tr.trans (tr_setW (i := i) (v := c.LA.b + BitVec.ofNat 64 (8 * c.LA.n)) ⟨hi.1, by omega⟩)
    (tr_setW (i := i + 1) (v := BitVec.ofNat 64 xs.length) ⟨by omega, hi.2⟩)) ?_
  refine ⟨rfl, ?_, Area.Keep.refl _ _, Area.Keep.refl _ _, ?_⟩
  · show (setW k (setW k c i _) (i + 1) _).LA.Keep
      { c.LA with W := NatList.put c.LA.W c.LA.n xs, n := c.LA.n + xs.length } (fun _ => False)
    rw [setW_LA, setW_LA]
    exact ⟨rfl, NatList.put_length hroom, Nat.le_add_right _ _,
      fun j hj _ => put_lo (by omega) hj _⟩
  ·
    show f.toNat ≤ (setW k (setW k c i _) (i + 1) _).fuel.toNat
    rw [setW_fuel, setW_fuel]
    exact hf

private theorem nl_ok {k : Nat} {c : Cells} {i : Nat} {xs : List Nat} {f : BitVec 64} (h : c.OK)
    (hroom : c.LA.n + xs.length ≤ c.LA.W.length) : (nlCells k c i xs f).OK := by
  have h1 := ok_setW (k := k) (i := i + 1) (v := BitVec.ofNat 64 xs.length)
    (ok_setW (k := k) (i := i) (v := c.LA.b + BitVec.ofNat 64 (8 * c.LA.n)) h)
  refine ⟨⟨?_, ?_⟩, h1.2.1, h1.2.2⟩
  · show c.LA.n + xs.length ≤ (NatList.put c.LA.W c.LA.n xs).length
    rw [NatList.put_length hroom]; exact hroom
  · show c.LA.b.toNat + 8 * (NatList.put c.LA.W c.LA.n xs).length < 2 ^ 64
    rw [NatList.put_length hroom]; exact h.1.2

/-- A NATLIST member, read by `pi_natlist` into LISTBUF, its pointer and count at the row's two words. -/
theorem ost_natlist {x : OArgs} {kvs : List (String × Json)} {sn : Nat} {cc : Cells} {j : Nat} {key : String}
    (hk1 : 1 ≤ x.k) (hk5 : x.k ≤ 5) (hob : x.ob + blockWords x.k ≤ (areaOf x.k x.c).n) (h : OSt x kvs sn cc)
    (hj : j < (tabOf x.k).m) (hkey : Key.ofString key = keyOf x.k j) (hfree : sn.testBit j = false)
    (hvk : (rowOf x.k j).vk = 3) (xs : List Nat) (f : BitVec 64) (hxs : ∀ v ∈ xs, v < 10 ^ 19)
    (hroom : cc.LA.n + xs.length ≤ cc.LA.W.length) (hf : f.toNat ≤ cc.fuel.toNat) :
    OSt x (kvs ++ [(key, .arr (xs.map NatList.numJ))]) (sn ||| 2 ^ j)
      (nlCells x.k cc (x.ob + (rowOf x.k j).off) xs f) := by
  obtain ⟨-, -, -, hoff1, hwd, -, -, -, -⟩ := rows_ok x.k hk1 hk5 j hj
  have hwidth : width (rowOf x.k j) = 2 := by simp [width, hvk]
  obtain ⟨hn0, -, -⟩ := tr_area h.tr
  obtain ⟨hnl, -⟩ := area_ok (k := x.k) h.ok
  obtain ⟨hLn, hL64⟩ := h.ok.1
  have hi : x.ob + (rowOf x.k j).off + 1 < (areaOf x.k cc).W.length := by omega
  have hxs64 : xs.length < 2 ^ 64 := by omega
  obtain ⟨fn, -, -, g0, g1, gne⟩ := nl_facts (k := x.k) (c := cc) (xs := xs) (f := f) hi
  refine ost_step hk1 hk5 h hj hkey hfree ?_ (nl_tr ⟨by omega, by omega⟩ hroom hf) (nl_ok h.ok hroom) ?_ ?_ ?_
    (fst_natlist hk1 hk5 hob h.tr h.ok h.fr hj hfree hvk xs f hroom)
  · unfold ValAt
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hvk]
    refine ⟨xs, rfl, ⟨?_, cc.LA.n, ?_, ?_, ?_⟩, cc.LA.n, ?_, ?_⟩
    · rw [g1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxs64]
    · rw [g0]; rfl
    · show cc.LA.n + xs.length ≤ (NatList.put cc.LA.W cc.LA.n xs).length
      rw [NatList.put_length hroom]; exact hroom
    · intro j' hj'
      show some xs[j'] = some (wn (NatList.put cc.LA.W cc.LA.n xs) (cc.LA.n + j'))
      have hv := hxs xs[j'] (List.getElem_mem hj')
      simp only [wn]
      rw [put_mid hLn hj', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · rw [g0]; rfl
    · show cc.LA.n + 1 * ((areaOf x.k (nlCells x.k cc (x.ob + (rowOf x.k j).off) xs f)).W.getD
        (x.ob + (rowOf x.k j).off + 1) 0#64).toNat ≤ cc.LA.n + xs.length
      rw [g1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxs64]; omega
  · intro _; exact fn
  · intro _; exact nl_IA_n
  · intro i' d hne
    exact gne i' (fun e => hne 0 (by omega) (by omega)) (fun e => hne 1 (by omega) (by omega)) d

/-- An OBJLIST member, read by `pi_objlist` (its `ListRes` at the row's two words, element kind the row's). -/
theorem ost_objlist {x : OArgs} {kvs : List (String × Json)} {sn : Nat} {cc c' : Cells} {j : Nat} {key : String}
    (hk1 : 1 ≤ x.k) (hk5 : x.k ≤ 5) (hob : x.ob + blockWords x.k ≤ (areaOf x.k x.c).n) (h : OSt x kvs sn cc)
    (hj : j < (tabOf x.k).m) (hkey : Key.ofString key = keyOf x.k j) (hfree : sn.testBit j = false)
    (hvk : (rowOf x.k j).vk = 4) {vs : List Json} {os : List ObjRec}
    (hdec : vs.mapM (decodeK (rowOf x.k j).sub) = .ok os)
    (hd0 : c'.IA.W.getD (x.ob + (rowOf x.k j).off) 0#64 =
      (areaOf (rowOf x.k j).sub cc).b + BitVec.ofNat 64 (8 * (areaOf (rowOf x.k j).sub cc).n))
    (hd1 : c'.IA.W.getD (x.ob + (rowOf x.k j).off + 1) 0#64 = BitVec.ofNat 64 os.length)
    (htop : (areaOf (rowOf x.k j).sub c').n =
      (areaOf (rowOf x.k j).sub cc).n + blockWords (rowOf x.k j).sub * os.length)
    (hblk : ∀ i (hi : i < os.length), BlockAt (rowOf x.k j).sub c'.LA c'.IA c'.RA
      ((areaOf (rowOf x.k j).sub cc).n + blockWords (rowOf x.k j).sub * i) os[i])
    (hkeep : cc.Keep c' (fun i => i = x.ob + (rowOf x.k j).off ∨ i = x.ob + (rowOf x.k j).off + 1)
      (fun _ => False))
    (hok : c'.OK) (h4 : (rowOf x.k j).sub = 4 → c'.IA.n = cc.IA.n)
    (hlf : ListFresh (rowOf x.k j).sub c'.IA.W c'.LA.b c'.RA.b (areaOf (rowOf x.k j).sub cc).n os.length
      (tops cc) (tops c')) :
    OSt x (kvs ++ [(key, .arr vs)]) (sn ||| 2 ^ j) c' := by
  obtain ⟨-, -, -, hoff1, hwd, -, -, hcond, -⟩ := rows_ok x.k hk1 hk5 j hj
  have hwidth : width (rowOf x.k j) = 2 := by simp [width, hvk]
  have hk35 := hcond hvk
  have hk4 : x.k ≠ 4 := by omega
  have hA : ∀ c : Cells, areaOf x.k c = c.IA := fun c => by simp [areaOf, hk4]
  have hsub1 : 1 ≤ (rowOf x.k j).sub ∧ (rowOf x.k j).sub ≤ 4 := by omega
  have hbs := bw_pos hsub1.1 (by omega : (rowOf x.k j).sub ≤ 5)
  obtain ⟨hn0, -, -⟩ := tr_area h.tr
  rw [hA, hA] at hn0
  rw [hA] at hob
  obtain ⟨hnl', hb64'⟩ := area_ok (k := (rowOf x.k j).sub) hok
  have hbsub : (areaOf (rowOf x.k j).sub c').b = (areaOf (rowOf x.k j).sub cc).b := by
    unfold areaOf; split
    · exact hkeep.2.2.2.1.1
    · exact hkeep.2.2.1.1
  have hlos : os.length ≤ blockWords (rowOf x.k j).sub * os.length := Nat.le_mul_of_pos_left _ hbs
  have hos : os.length < 2 ^ 64 := by omega
  refine ost_step' hk1 hk5 h hj hkey hfree ?_ ?_ hok ?_ ?_ ?_
    (fst_objlist hk1 hk5 (by rw [hA]; exact hob) h.tr h.ok h.fr hj hfree hvk hd0 hd1 htop hkeep hok h4 hlf)
  · unfold ValAt
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hA]
    refine ⟨vs, os, (areaOf (rowOf x.k j).sub cc).n, rfl, hdec, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [hd0, hbsub]
    · rw [hd1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hos, htop]; exact Nat.le_refl _
    · simp only [wn]; rw [hd1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hos]
    · intro hs4
      have : areaOf (rowOf x.k j).sub cc = cc.IA := by simp [areaOf, hs4]
      rw [this]; omega
    · exact hblk
  · unfold Tr
    simp only [hk4, ↓reduceIte]
    exact ⟨hkeep.1, hkeep.2.1, hkeep.2.2.1.mono (fun i hi => by simp only [Span]; omega), hkeep.2.2.2.1,
      hkeep.2.2.2.2⟩
  · intro h5
    have hk3 : x.k = 3 := by omega
    rw [hA, hA]; exact h4 (by omega)
  · intro h; exact absurd h hk4
  · intro i hi hne d
    rw [hA, hA]
    exact getD_keep h.ok.2.1.1 hkeep.2.2.1 (by omega) (fun e => by
      rcases e with e | e
      · exact hne 0 (by omega) (by omega)
      · exact hne 1 (by omega) (by omega)) d

/-! ## The close -/

/-- **The close's result**: the object read, its required bits seen, word 0 of the block written with the seen
bits: `ObjRes`. -/
theorem close_res {x : OArgs} {c : Nat} {kvs : List (String × Json)} {sn : Nat} {cc : Cells}
    (hk1 : 1 ≤ x.k) (hk5 : x.k ≤ 5) (hob : x.ob + blockWords x.k ≤ (areaOf x.k x.c).n) (h : CInv x c kvs sn cc)
    (hreq : sn &&& (tabOf x.k).req = (tabOf x.k).req) :
    ObjRes x (x.p + BitVec.ofNat 64 (c + 1)) (setW x.k cc x.ob (BitVec.ofNat 64 sn)) := by
  obtain ⟨c_lt, nolf, val, st⟩ := h
  have hsn32 := ost_lt st
  obtain ⟨seen, stt, hdec, hsn⟩ := st.dec
  have hreq' : seen &&& (kindOf x.k).req = (kindOf x.k).req := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_and, req_tab hk1 hk5, hsn]; exact hreq
  have hbw := bw_pos hk1 hk5
  obtain ⟨hn0, -, -⟩ := tr_area st.tr
  obtain ⟨hnl, -⟩ := area_ok (k := x.k) st.ok
  have hi : x.ob < (areaOf x.k cc).W.length := by omega
  have htr2 : Tr x.k x.ob cc (setW x.k cc x.ob (BitVec.ofNat 64 sn)) := tr_setW ⟨Nat.le_refl _, by omega⟩
  have hm' : Members x.k (setW x.k cc x.ob (BitVec.ofNat 64 sn)) x.ob sn kvs := by
    refine members_frame hk1 hk5 st.mem st.ok htr2 (fun j' hj' _ i _ d => ?_)
    obtain ⟨-, -, -, hoff1, -⟩ := rows_ok x.k hk1 hk5 j' hj'
    rw [areaOf_setW]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega : x.ob ≠ x.ob + (rowOf x.k j').off + i)]
  have hw0 : wn (areaOf x.k (setW x.k cc x.ob (BitVec.ofNat 64 sn))).W x.ob = seen.toNat := by
    rw [areaOf_setW]
    simp only [wn, List.getD_eq_getElem?_getD, List.getElem?_set_self hi, Option.getD_some, BitVec.toNat_ofNat]
    rw [hsn]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨c + 1, .obj kvs, (kindOf x.k).fin stt, rfl, by omega, nolf, ?_, obj_ok hdec hreq',
    final_all hk1 hk5 hdec hm'.at hreq' hw0, Tr.trans st.tr htr2, ok_setW st.ok, fun h5 => ?_, fun h4 => ?_,
    fst_close hk1 hk5 hob st.tr st.ok st.fr hreq⟩
  · rw [NatList.line_drop_eq (by omega) nolf]; exact val
  · rw [areaOf_setW]; exact st.top1 h5
  · rw [keep_setW.2.2.2.1]; exact st.top2 h4

end ConLecheX86.Prove.F1.PiObj
