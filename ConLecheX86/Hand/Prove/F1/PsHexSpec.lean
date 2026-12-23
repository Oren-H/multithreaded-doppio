import ConLecheX86.Prove.F1.PsStrC16
import ConLeche.Verify.Scan.Spec.Schema

open Kraken.X64

open X86WP.Heap X86WP.Mech
open ConLeche.Frontend

namespace ConLecheX86.Hand.Prove.F1.PsHex

/-- `ByteArray.toList`'s loop gives the bytes from its index on. -/
theorem toList_loop (a : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop a i r = r.reverse ++ a.data.toList.drop i := by
  fun_induction ByteArray.toList.loop a i r with
  | case1 i r h ih =>
    rw [ih]
    have h' : i < a.data.toList.length := by simp only [Array.length_toList]; exact h
    rw [List.drop_eq_getElem_cons h', List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 2
    simp only [ByteArray.get!, Array.getElem_toList]
    exact getElem!_pos a.data i h
  | case2 i r h =>
    have h' : a.data.toList.length ≤ i := by simp only [Array.length_toList]; exact Nat.le_of_not_lt h
    rw [List.drop_eq_nil_of_le h', List.append_nil]

theorem toList_data (a : ByteArray) : a.toList = a.data.toList := by
  rw [ByteArray.toList, toList_loop]; rfl

/-- One more pair of digits after a list of bytes that has a value. -/
theorem hexBytes_snoc {c d : UInt8} {h l : Nat} (hc : Spec.hexDigit? c = some h) (hd : Spec.hexDigit? d = some l) :
    ∀ (B : List UInt8) (v : List UInt8), Spec.hexBytes? B = some v →
      Spec.hexBytes? (B ++ [c, d]) = some (v ++ [UInt8.ofNat (16 * h + l)])
  | [], v, hv => by
    simp only [Spec.hexBytes?, Option.some.injEq] at hv
    subst hv
    simp [Spec.hexBytes?, hc, hd]
  | [_], _, hv => by simp [Spec.hexBytes?] at hv
  | a :: b :: B, v, hv => by
    simp only [Spec.hexBytes?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hv
    obtain ⟨h', hh', l', hl', w, hw, rfl⟩ := hv
    have ih := hexBytes_snoc hc hd B w hw
    show Spec.hexBytes? (a :: b :: (B ++ [c, d])) = _
    simp [Spec.hexBytes?, hh', hl', ih]

/-- The value of the first `k + 1` pairs from the value of the first `k`. -/
theorem hexBytes_step {B v : List UInt8} {k h l : Nat} {c d : UInt8} (hv : Spec.hexBytes? (B.take (2 * k)) = some v)
    (h0 : B[2 * k]? = some c) (h1 : B[2 * k + 1]? = some d) (hc : Spec.hexDigit? c = some h)
    (hd : Spec.hexDigit? d = some l) :
    Spec.hexBytes? (B.take (2 * (k + 1))) = some (v ++ [UInt8.ofNat (16 * h + l)]) := by
  have e : B.take (2 * (k + 1)) = B.take (2 * k) ++ [c, d] := by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, List.take_add_one, List.take_add_one, h0, h1]
    simp
  rw [e]
  exact hexBytes_snoc hc hd _ _ hv

/-- A byte that passes `subl $48; cmpl $9` is a digit `0` .. `9`; its value is the register. -/
theorem digit_num {b : BitVec 8} (h : (9#32).ult (BitVec.setWidth 32 b - 48#32) = false) :
    ∃ v ≤ 15, Spec.hexDigit? (UInt8.ofBitVec b) = some v ∧
      BitVec.setWidth 64 (BitVec.setWidth 32 b - 48#32) = BitVec.ofNat 64 v := by
  have hb := b.isLt
  simp only [BitVec.ult, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    decide_eq_false_iff_not] at h
  have h1 : 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by omega
  refine ⟨b.toNat - 48, by omega, ?_, ?_⟩
  · simp only [Spec.hexDigit?, UInt8.toNat_ofBitVec, h1, and_self, ite_true]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega

/-- A byte that fails `cmpl $9` and passes `subl $49; cmpl $5` is a digit `a` .. `f`; its value is the register after
`addl $10`. -/
theorem digit_alpha {b : BitVec 8} (h : (9#32).ult (BitVec.setWidth 32 b - 48#32) = true)
    (h' : (5#32).ult (BitVec.setWidth 32 b - 97#32) = false) :
    ∃ v ≤ 15, Spec.hexDigit? (UInt8.ofBitVec b) = some v ∧
      BitVec.setWidth 64 (BitVec.setWidth 32 b - 87#32) = BitVec.ofNat 64 v := by
  have hb := b.isLt
  simp only [BitVec.ult, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    decide_eq_false_iff_not, decide_eq_true_eq] at h h'
  have h1 : 97 ≤ b.toNat ∧ b.toNat ≤ 102 := by omega
  have h2 : ¬ (48 ≤ b.toNat ∧ b.toNat ≤ 57) := by omega
  refine ⟨b.toNat - 87, by omega, ?_, ?_⟩
  · simp only [Spec.hexDigit?, UInt8.toNat_ofBitVec, h1, h2, and_self, ite_true, ite_false]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega

/-- The byte that `shll $4; addl` makes of two digits. -/
theorem pair_byte {h l : Nat} (hh : h ≤ 15) (hl : l ≤ 15) :
    BitVec.setWidth 8 (BitVec.setWidth 32 (BitVec.ofNat 64 l) + BitVec.setWidth 32 (BitVec.ofNat 64 h) <<< 4) =
      BitVec.ofNat 8 (16 * h + l) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  omega

/-- A byte list after the byte `v` is stored at `k`. -/
theorem store_eq {buf : List (BitVec 8)} {k : Nat} (v : BitVec 8) (hk : k < buf.length) :
    replaceWindow buf k 1 (bytesW .W8 v) = buf.take k ++ v :: buf.drop (k + 1) := by
  have hb : bytesW .W8 v = [v] := by
    rw [bytesW_W8]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  rw [hb]
  simp [replaceWindow]

theorem store_length {buf : List (BitVec 8)} {k : Nat} (v : BitVec 8) (hk : k < buf.length) :
    (buf.take k ++ v :: buf.drop (k + 1)).length = buf.length := by
  simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]; omega

/-- The bytes after the store are the old ones. -/
theorem store_get {buf : List (BitVec 8)} {k j : Nat} (v : BitVec 8) (hk : k < buf.length) (hj : k < j) :
    (buf.take k ++ v :: buf.drop (k + 1))[j]? = buf[j]? := by
  rw [List.getElem?_append_right (by simp only [List.length_take]; omega), List.length_take,
    Nat.min_eq_left (Nat.le_of_lt hk), show j - k = (j - k - 1) + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_drop]
  congr 1; omega

/-- The bytes up to the store: the old ones and the byte stored. -/
theorem store_take {buf : List (BitVec 8)} {k : Nat} (v : BitVec 8) (hk : k < buf.length) :
    (buf.take k ++ v :: buf.drop (k + 1)).take (k + 1) = buf.take k ++ [v] := by
  have hl : (buf.take k).length = k := by simp only [List.length_take]; omega
  rw [List.take_append, hl, show k + 1 - k = 1 by omega, List.take_of_length_le (by omega)]
  simp

end ConLecheX86.Hand.Prove.F1.PsHex
