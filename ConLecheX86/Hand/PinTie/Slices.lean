import ConLecheX86.Hand.PinTie.Defs
import ConLeche.Kernel.NatOpPins

namespace ConLecheX86.Hand.PinTie

open ConLeche ConLecheX86.Model ConLecheX86.Model.Pins

/-! ## `ByteArray.toList` and `ByteArray.get!` as list operations -/

theorem toList_loop_eq (bs : ByteArray) :
    ∀ (k i : Nat) (r : List UInt8), bs.size - i = k →
      ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i
  | 0, i, r, hk => by
    rw [ByteArray.toList.loop]
    have h1 : ¬ i < bs.size := by omega
    have h2 : bs.data.toList.length ≤ i := by simp; omega
    simp [h1, List.drop_eq_nil_of_le h2]
  | k + 1, i, r, hk => by
    rw [ByteArray.toList.loop]
    have h1 : i < bs.size := by omega
    have h2 : i < bs.data.toList.length := by simpa using h1
    rw [ite_eq_left h1, toList_loop_eq bs k (i + 1) _ (by omega), List.drop_eq_getElem_cons h2]
    cases bs with
    | mk a =>
      have h3 : i < a.size := h1
      simp [ByteArray.get!, getElem!_pos a i h3]

/-- `ByteArray.toList` is the list of the data. -/
theorem toList_eq (bs : ByteArray) : bs.toList = bs.data.toList := by
  simp [ByteArray.toList, toList_loop_eq bs _ 0 [] rfl]

/-- A byte of a buffer made from a list: the list's element (`0` past its end). -/
theorem get!_list (l : List UInt8) (i : Nat) : ByteArray.get! ⟨l.toArray⟩ i = l[i]?.getD 0 := by
  by_cases h : i < l.length
  · have h' : i < l.toArray.size := by simpa using h
    simp [ByteArray.get!, h]
  · have h' : ¬ i < l.toArray.size := by simpa using h
    simp only [ByteArray.get!, getElem!_neg l.toArray i h']
    rw [List.getElem?_eq_none (by omega)]
    rfl

/-! ## The three readings of the decoder -/

/-- **A slice of a buffer made from a list** is the list's `drop` then `take`. -/
theorem extract_list (l : List UInt8) (lo hi : Nat) :
    (ByteArray.extract ⟨l.toArray⟩ lo hi).toList = (l.drop lo).take (hi - lo) := by
  rw [toList_eq, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]

theorem foldr_range_u64 (f : Nat → Nat) :
    (List.range 8).foldr (fun i acc => acc * 256 + f i) 0 =
      f 0 + 256 * (f 1 + 256 * (f 2 + 256 * (f 3 + 256 * (f 4 + 256 * (f 5 + 256 * (f 6 + 256 *
        (f 7 + 256 * 0))))))) := by
  simp [List.range, List.range.loop]
  omega

/-- **The length word of a buffer made from a list** is the little-endian value of its 8 bytes. -/
theorem u64le_list (l : List UInt8) (o : Nat) (h : o + 8 ≤ l.length) :
    u64le ⟨l.toArray⟩ o = leNat ((l.drop o).take 8) := by
  unfold u64le
  rw [foldr_range_u64]
  simp only [get!_list, ← List.getElem?_drop]
  have hlen : 8 ≤ (l.drop o).length := by simp; omega
  generalize l.drop o = m at hlen ⊢
  match m, hlen with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: _, _ => simp [leNat]

/-- **The length word `le8 n` reads as `n`** (for `n` below `2 ^ 64`). -/
theorem leNat_le8 (n : Nat) (h : n < 2 ^ 64) : leNat (le8 n) = n := by
  simp [le8, leNat, List.range, List.range.loop]
  omega

/-! ## The pin view of a buffer of framed slices -/

/-- Slices, each after its 8-byte little-endian length. -/
def frames : List (List UInt8) → List UInt8
  | [] => []
  | d :: ds => le8 d.length ++ d ++ frames ds

/-- The pin view of framed slices, structurally: the variants in order, up to the first slice that does not
scan and build. -/
def pinsL : List (List UInt8) → List NatOpPinSet
  | [] => []
  | d :: ds =>
    match variantL d with
    | some x => x :: pinsL ds
    | none => []

theorem le8_length (n : Nat) : (le8 n).length = 8 := by simp [le8]

/-- The slice after a length word of a framed buffer. -/
theorem sliceAt_frame (pre d rest : List UInt8) (hd : d.length < 2 ^ 64) :
    sliceAt ⟨(pre ++ (le8 d.length ++ d ++ rest)).toArray⟩ pre.length = some d.length := by
  have hsz : (ByteArray.mk (pre ++ (le8 d.length ++ d ++ rest)).toArray).size =
      pre.length + 8 + d.length + rest.length := by
    show (pre ++ (le8 d.length ++ d ++ rest)).toArray.size = _
    simp [le8_length] <;> omega
  have hw : u64le ⟨(pre ++ (le8 d.length ++ d ++ rest)).toArray⟩ pre.length = d.length := by
    rw [u64le_list _ _ (by simp [le8_length] <;> omega)]
    rw [List.drop_left' rfl, List.append_assoc, List.take_left' (le8_length _), leNat_le8 _ hd]
  unfold sliceAt
  rw [hsz, hw, ite_eq_left (by omega), ite_eq_left (by omega)]

theorem variantE_frame (pre d rest : List UInt8) :
    variantE ⟨(pre ++ (le8 d.length ++ d ++ rest)).toArray⟩ (pre.length + 8) d.length = variantL d := by
  rw [variantE_eq, extract_list]
  congr 1
  have : pre ++ (le8 d.length ++ d ++ rest) = (pre ++ le8 d.length) ++ (d ++ rest) := by simp
  rw [this, List.drop_left' (by simp [le8_length]), Nat.add_sub_cancel_left, List.take_left' rfl]

theorem sliceAt_short (l : List UInt8) (o : Nat) (h : l.length < o + 8) :
    sliceAt ⟨l.toArray⟩ o = none := by
  unfold sliceAt
  have : ¬ o + 8 ≤ (ByteArray.mk l.toArray).size := by
    show ¬ o + 8 ≤ l.toArray.size
    simp; omega
  rw [ite_eq_right this]

/-- **The pin view of a buffer of framed slices** (from the offset after a prefix, with fewer than 8 bytes
after the last slice) is the structural `pinsL` of the slices. -/
theorem pinsFrom_frames (rest : List UInt8) (hr : rest.length < 8) :
    ∀ (ds : List (List UInt8)) (pre : List UInt8), (∀ d ∈ ds, d.length < 2 ^ 64) →
      pinsFrom ⟨(pre ++ (frames ds ++ rest)).toArray⟩ pre.length = pinsL ds
  | [], pre, _ => by
    rw [pinsFrom.eq_def]
    rw [sliceAt_short _ _ (by simp [frames]; omega)]
    rfl
  | d :: ds, pre, hl => by
    have hd : d.length < 2 ^ 64 := hl d (by simp)
    have hds : ∀ d ∈ ds, d.length < 2 ^ 64 := fun d' h' => hl d' (by simp [h'])
    have eb : pre ++ (frames (d :: ds) ++ rest) = pre ++ (le8 d.length ++ d ++ (frames ds ++ rest)) := by
      simp [frames]
    rw [pinsFrom.eq_def]
    split
    · rename_i h
      rw [eb, sliceAt_frame _ _ _ hd] at h
      cases h
    · rename_i L h
      rw [eb, sliceAt_frame _ _ _ hd] at h
      cases h
      rw [eb, variantE_frame]
      have ih : pinsFrom ⟨(pre ++ (le8 d.length ++ d ++ (frames ds ++ rest))).toArray⟩
          (pre.length + 8 + d.length) = pinsL ds := by
        have := pinsFrom_frames rest hr ds (pre ++ le8 d.length ++ d) hds
        simpa [le8_length, List.append_assoc, Nat.add_assoc] using this
      simp only [pinsL]
      cases variantL d with
      | none => rfl
      | some x => simp only; rw [ih]

/-- **The pin view of a buffer of framed slices.** -/
theorem pinsOfBuf_frames (ds : List (List UInt8)) (rest : List UInt8) (hr : rest.length < 8)
    (hl : ∀ d ∈ ds, d.length < 2 ^ 64) :
    pinsOfBuf ⟨(frames ds ++ rest).toArray⟩ = pinsL ds := by
  have := pinsFrom_frames rest hr ds [] hl
  simpa [pinsOfBuf] using this

theorem buf5_eq (d0 d1 d2 d3 d4 : List UInt8) :
    buf5 d0 d1 d2 d3 d4 = frames [d0, d1, d2, d3, d4] ++ [] := by
  simp [buf5, frames]

/-- **The pin view of a five-slice buffer** is the five variants, in order, and nothing after them. -/
theorem pinsOfBuf_buf5 {d0 d1 d2 d3 d4 : List UInt8} {v0 v1 v2 v3 v4 : NatOpPinSet}
    (h0 : variantL d0 = some v0) (h1 : variantL d1 = some v1) (h2 : variantL d2 = some v2)
    (h3 : variantL d3 = some v3) (h4 : variantL d4 = some v4)
    (hl : ∀ d ∈ [d0, d1, d2, d3, d4], d.length < 2 ^ 64) :
    pinsOfBuf ⟨(buf5 d0 d1 d2 d3 d4).toArray⟩ = [v0, v1, v2, v3, v4] := by
  rw [buf5_eq, pinsOfBuf_frames _ _ (by simp) hl]
  simp [pinsL, h0, h1, h2, h3, h4]

/-- con-leche's pin list is its five variants, in order. -/
theorem natOpPinSets_eq :
    natOpPinSets = [natOpPinSet_v0, natOpPinSet_v1, natOpPinSet_v2, natOpPinSet_v3, natOpPinSet_v4] := rfl

/-- **The pin view of a five-slice buffer is con-leche's pin list** when the five slices decode to its five
variants. -/
theorem pinsOfBuf_natOpPinSets {d0 d1 d2 d3 d4 : List UInt8}
    (h0 : variantL d0 = some natOpPinSet_v0) (h1 : variantL d1 = some natOpPinSet_v1)
    (h2 : variantL d2 = some natOpPinSet_v2) (h3 : variantL d3 = some natOpPinSet_v3)
    (h4 : variantL d4 = some natOpPinSet_v4)
    (hl : ∀ d ∈ [d0, d1, d2, d3, d4], d.length < 2 ^ 64) :
    pinsOfBuf ⟨(buf5 d0 d1 d2 d3 d4).toArray⟩ = natOpPinSets := by
  rw [natOpPinSets_eq]
  exact pinsOfBuf_buf5 h0 h1 h2 h3 h4 hl

end ConLecheX86.Hand.PinTie
