import ConLecheX86.Prove.F10.HoistTabC16

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F10.HoistC16

/-! ## The stacks -/

theorem stk_pushD {R0 : Nat} {sk : List (BitVec 32)} {ds ws : List Nat} {m : Nat} (h : StkOK R0 sk ds ws)
    (hroom : ds.length + ws.length < R0) (hm : m < 2 ^ 32) :
    StkOK R0 (sk.set ds.length (BitVec.ofNat 32 m)) (ds ++ [m]) ws := by
  obtain ⟨hlen, _, hdlo, hwhi, hdlt, hwlt⟩ := h
  have hn : ds.length < sk.length := by omega
  refine ⟨by rw [List.length_set, hlen], by simp only [List.length_append, List.length_singleton]; omega,
    ?_, ?_, ?_, hwlt⟩
  · rw [List.length_append, List.length_singleton, List.take_set, List.take_add_one, hdlo,
      List.getElem?_eq_getElem hn, Option.toList_some, List.set_append]
    simp
  · rw [List.drop_set_of_lt (by omega), hwhi]
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hdlt x hx
    · rw [List.mem_singleton.mp hx]; exact hm

theorem stk_popD {R0 : Nat} {sk : List (BitVec 32)} {ds ws : List Nat} {m : Nat} (h : StkOK R0 sk (ds ++ [m]) ws) :
    StkOK R0 sk ds ws ∧ sk.getD ds.length 0 = BitVec.ofNat 32 m := by
  obtain ⟨hlen, hroom, hdlo, hwhi, hdlt, hwlt⟩ := h
  simp only [List.length_append, List.length_singleton] at hroom hdlo
  refine ⟨⟨hlen, by omega, ?_, hwhi, fun x hx => hdlt x (List.mem_append_left _ hx), hwlt⟩, ?_⟩
  · have e := congrArg (List.take ds.length) hdlo
    rw [List.take_take, Nat.min_eq_left (by omega), List.map_append,
      List.take_left' (by rw [List.length_map])] at e
    exact e
  · have e := congrArg (fun l => l[ds.length]?) hdlo
    simp only [List.getElem?_take_of_lt (Nat.lt_succ_self _), List.map_append, List.map_singleton] at e
    rw [List.getElem?_append_right (by simp), List.length_map, Nat.sub_self] at e
    rw [List.getD_eq_getElem?_getD, e]
    rfl

theorem stk_pushW {R0 : Nat} {sk : List (BitVec 32)} {ds ws : List Nat} {v : Nat} (h : StkOK R0 sk ds ws)
    (hroom : ds.length + ws.length < R0) (hv : v < 2 ^ 32) :
    StkOK R0 (sk.set (R0 - ws.length - 1) (BitVec.ofNat 32 v)) ds (v :: ws) := by
  obtain ⟨hlen, _, hdlo, hwhi, hdlt, hwlt⟩ := h
  have hk : R0 - ws.length - 1 < sk.length := by omega
  refine ⟨by rw [List.length_set, hlen], by simp only [List.length_cons]; omega, ?_, ?_, hdlt, ?_⟩
  · rw [List.take_set_of_le (by omega), hdlo]
  · have e1 : R0 - (v :: ws).length = R0 - ws.length - 1 := by simp only [List.length_cons]; omega
    have e2 : R0 - ws.length - 1 + 1 = R0 - ws.length := by omega
    rw [e1, List.drop_set]
    simp only [Nat.lt_irrefl, ↓reduceIte]
    rw [Nat.sub_self, List.drop_eq_getElem_cons hk, e2, hwhi]
    rfl
  · intro x hx
    rcases List.mem_cons.mp hx with hx | hx
    · rw [hx]; exact hv
    · exact hwlt x hx

theorem stk_popW {R0 : Nat} {sk : List (BitVec 32)} {ds ws : List Nat} {v : Nat} (h : StkOK R0 sk ds (v :: ws)) :
    StkOK R0 sk ds ws ∧ sk.getD (R0 - ws.length - 1) 0 = BitVec.ofNat 32 v := by
  obtain ⟨hlen, hroom, hdlo, hwhi, hdlt, hwlt⟩ := h
  simp only [List.length_cons] at hroom hwhi
  have e1 : R0 - (ws.length + 1) = R0 - ws.length - 1 := by omega
  have e2 : R0 - ws.length - 1 + 1 = R0 - ws.length := by omega
  rw [e1] at hwhi
  refine ⟨⟨hlen, by omega, hdlo, ?_, hdlt, fun x hx => hwlt x (List.mem_cons_of_mem _ hx)⟩, ?_⟩
  · have e := congrArg (List.drop 1) hwhi
    rw [List.drop_drop, e2] at e
    rw [e]; rfl
  · have e := congrArg (fun l => l[0]?) hwhi
    simp only [List.getElem?_drop, Nat.add_zero, List.map_cons, List.getElem?_cons_zero] at e
    rw [List.getD_eq_getElem?_getD, e]
    rfl

/-! ## The carve -/

/-- The bytes of a u32 cell list. -/
def u32Bytes (vs : List (BitVec 32)) : List (BitVec 8) := vs.flatMap unpack32

theorem u32Bytes_length (vs : List (BitVec 32)) : (u32Bytes vs).length = 4 * vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [u32Bytes, List.flatMap_cons, List.length_append, unpack32_length] at ih ⊢
    rw [ih, List.length_cons]; omega

/-- A u32 cell list is its bytes. -/
theorem pointsToWords32_eq_u32Bytes (a : BitVec 64) (vs : List (BitVec 32)) :
    (a ↦₃₂* vs) = (a ↦ₛ u32Bytes vs) := by
  induction vs generalizing a with
  | nil => rfl
  | cons v vs ih =>
    rw [pointsToWords32_cons, ih, pointsTo32_eq_pointsToBytes]
    show _ = a ↦ₛ (unpack32 v ++ u32Bytes vs)
    rw [pointsToBytes_append, unpack32_length]

private theorem zbytes_add' (a : BitVec 64) (m n : Nat) :
    (a ↦ₛ List.replicate (m + n) 0) = (a ↦ₛ List.replicate m 0) ∗ ((a + BitVec.ofNat 64 m) ↦ₛ List.replicate n 0) := by
  rw [← List.replicate_append_replicate, pointsToBytes_append, List.length_replicate]

private theorem unpack64_zero' : unpack64 0 = List.replicate 8 0 := by decide
private theorem unpack32_zero' : unpack32 0 = List.replicate 4 0 := by decide

private theorem unpackL_replicate_zero' (n : Nat) :
    unpackL (List.replicate n (0 : BitVec 64)) = List.replicate (8 * n) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, unpackL, List.flatMap_cons, ← unpackL, ih, unpack64_zero', Nat.mul_succ, Nat.add_comm,
      ← List.replicate_append_replicate]

private theorem words64_zero' (a : BitVec 64) (n : Nat) :
    (a ↦₆₄* List.replicate n (0 : BitVec 64)) = (a ↦ₛ List.replicate (8 * n) 0) := by
  rw [pointsToWords64_eq_pointsToBytes, unpackL_replicate_zero']

private theorem words32_zero' (a : BitVec 64) (n : Nat) :
    (a ↦₃₂* List.replicate n (0 : BitVec 32)) = (a ↦ₛ List.replicate (4 * n) 0) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, pointsToWords32_cons, ih, pointsTo32_eq_pointsToBytes, unpack32_zero', Nat.mul_succ,
      Nat.add_comm, ← List.replicate_append_replicate, pointsToBytes_append, List.length_replicate]

/-- Two adjacent byte runs at offsets `a` and `b = a + |xs|` of a base are one run. -/
private theorem bytes_join (base : BitVec 64) (a b : Nat) (xs ys : List (BitVec 8)) (h : b = a + xs.length) :
    ((base + BitVec.ofNat 64 a) ↦ₛ xs) ∗ ((base + BitVec.ofNat 64 b) ↦ₛ ys) =
      ((base + BitVec.ofNat 64 a) ↦ₛ (xs ++ ys)) := by
  rw [pointsToBytes_append, BitVec.add_assoc, BitVec.ofNat_add_ofNat, h]

theorem area_split (hb : BitVec 64) (H cap r8 vcap R0 : Nat) (h4 : r8 % 4 = 0)
    (hle : 8 * cap + 2 * r8 + 8 * vcap + 4 * R0 ≤ H) :
    (hb ↦ₛ List.replicate H 0) =
      ((hb ↦₆₄* List.replicate cap 0) ∗
      (((hb + BitVec.ofNat 64 (8 * cap)) ↦₃₂* List.replicate (r8 / 4) 0) ∗
      (((hb + BitVec.ofNat 64 (8 * cap + r8)) ↦₃₂* List.replicate (r8 / 4) 0) ∗
      (((hb + BitVec.ofNat 64 (8 * cap + 2 * r8)) ↦₆₄* List.replicate vcap 0) ∗
      (((hb + BitVec.ofNat 64 (8 * cap + 2 * r8 + 8 * vcap)) ↦₃₂* List.replicate R0 0) ∗
      ((hb + BitVec.ofNat 64 (8 * cap + 2 * r8 + 8 * vcap + 4 * R0)) ↦ₛ
        List.replicate (H - (8 * cap + 2 * r8 + 8 * vcap + 4 * R0)) 0)))))) := by
  have h8 : 4 * (r8 / 4) = r8 := by omega
  rw [words64_zero', words32_zero', words32_zero', words64_zero', words32_zero', h8]
  rw [bytes_join hb (8 * cap + 2 * r8 + 8 * vcap) (8 * cap + 2 * r8 + 8 * vcap + 4 * R0)
      (List.replicate (4 * R0) 0) _ (by rw [List.length_replicate]),
    bytes_join hb (8 * cap + 2 * r8) (8 * cap + 2 * r8 + 8 * vcap)
      (List.replicate (8 * vcap) 0) _ (by rw [List.length_replicate]),
    bytes_join hb (8 * cap + r8) (8 * cap + 2 * r8)
      (List.replicate r8 0) _ (by rw [List.length_replicate]; omega),
    bytes_join hb (8 * cap) (8 * cap + r8)
      (List.replicate r8 0) _ (by rw [List.length_replicate])]
  simp only [List.replicate_append_replicate]
  rw [← zbytes_add']
  congr 2
  omega

theorem area_join (hb : BitVec 64) (ixs : List (BitVec 64)) (ts os : List (BitVec 32)) (vs : List (BitVec 64))
    (sk : List (BitVec 32)) (rest : List (BitVec 8)) :
      ((hb ↦₆₄* ixs) ∗
      (((hb + BitVec.ofNat 64 (8 * ixs.length)) ↦₃₂* ts) ∗
      (((hb + BitVec.ofNat 64 (8 * ixs.length + 4 * ts.length)) ↦₃₂* os) ∗
      (((hb + BitVec.ofNat 64 (8 * ixs.length + 4 * ts.length + 4 * os.length)) ↦₆₄* vs) ∗
      (((hb + BitVec.ofNat 64 (8 * ixs.length + 4 * ts.length + 4 * os.length + 8 * vs.length)) ↦₃₂* sk) ∗
      ((hb + BitVec.ofNat 64 (8 * ixs.length + 4 * ts.length + 4 * os.length + 8 * vs.length + 4 * sk.length)) ↦ₛ
        rest)))))) =
    (hb ↦ₛ (unpackL ixs ++ u32Bytes ts ++ u32Bytes os ++ unpackL vs ++ u32Bytes sk ++ rest)) := by
  rw [pointsToWords64_eq_pointsToBytes, pointsToWords32_eq_u32Bytes, pointsToWords32_eq_u32Bytes,
    pointsToWords64_eq_pointsToBytes, pointsToWords32_eq_u32Bytes]
  rw [bytes_join hb (8 * ixs.length + 4 * ts.length + 4 * os.length + 8 * vs.length)
      (8 * ixs.length + 4 * ts.length + 4 * os.length + 8 * vs.length + 4 * sk.length)
      (u32Bytes sk) rest (by rw [u32Bytes_length]),
    bytes_join hb (8 * ixs.length + 4 * ts.length + 4 * os.length)
      (8 * ixs.length + 4 * ts.length + 4 * os.length + 8 * vs.length)
      (unpackL vs) _ (by rw [unpackL_length]),
    bytes_join hb (8 * ixs.length + 4 * ts.length)
      (8 * ixs.length + 4 * ts.length + 4 * os.length)
      (u32Bytes os) _ (by rw [u32Bytes_length]),
    bytes_join hb (8 * ixs.length) (8 * ixs.length + 4 * ts.length)
      (u32Bytes ts) _ (by rw [u32Bytes_length])]
  have e : 8 * ixs.length = (unpackL ixs).length := (unpackL_length ixs).symm
  rw [e, ← pointsToBytes_append]
  simp only [List.append_assoc]

theorem area_join_length (ixs : List (BitVec 64)) (ts os : List (BitVec 32)) (vs : List (BitVec 64))
    (sk : List (BitVec 32)) (rest : List (BitVec 8)) :
    (unpackL ixs ++ u32Bytes ts ++ u32Bytes os ++ unpackL vs ++ u32Bytes sk ++ rest).length =
      8 * ixs.length + 4 * ts.length + 4 * os.length + 8 * vs.length + 4 * sk.length + rest.length := by
  simp only [List.length_append, unpackL_length, u32Bytes_length]

end ConLecheX86.Prove.F10.HoistC16
