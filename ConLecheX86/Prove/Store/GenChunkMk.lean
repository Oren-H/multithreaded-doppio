import ConLecheX86.Prove.Store.GenMk
import ConLecheX86.Prove.Store.FixMakers
import ConLecheX86Text.Pa1
import X86WP.Loop.Tactic
import ConLecheX86.Prove.Store.GenVarLemmas
import X86WP.Heap.Store
import X86WP.Heap.FieldBytes
import AsmRead
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Store.GenChunkMk

set_option linter.unusedSectionVars false

variable [XHost]

namespace BigNat

open MkBigNat

end BigNat

namespace Str

omit [XHost] in
theorem shr3 {r : BitVec 64} {n : Nat} (h : r.toNat = n) (h32 : n < 2 ^ 32) :
    (r + 7#64) >>> 3 = BitVec.ofNat 64 ((n + 7) / 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, h, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem shr_toNat3 (r : BitVec 64) : (r >>> 3).toNat = r.toNat / 8 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

omit [XHost] in
theorem q0_of_shr {r : BitVec 64} {n : Nat} (hr : r.toNat = n) (h : r >>> 3 = 0#64) : n / 8 = 0 := by
  have := congrArg BitVec.toNat h
  rw [shr_toNat3, hr] at this
  exact this

omit [XHost] in
theorem qpos_of_shr {r : BitVec 64} {n : Nat} (hr : r.toNat = n) (h : (r >>> 3 == 0#64) = false) : 0 < n / 8 := by
  have hne : r >>> 3 ≠ 0#64 := fun e => by rw [e] at h; exact absurd h (by decide)
  have : (r >>> 3).toNat ≠ 0 := fun e => hne (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
  rw [shr_toNat3, hr] at this
  omega

omit [XHost] in
theorem rdx_toNat {m : Nat} (h : m < 2 ^ 60) : (BitVec.ofNat 64 m + 2#64).toNat = m + 2 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem leNat_map : ∀ (l : List UInt8),
    X86WP.Heap.leNat (l.map UInt8.toBitVec) = ConLecheX86.Prove.Store.leNat l
  | [] => rfl
  | b :: l => by rw [List.map_cons, X86WP.Heap.leNat_cons, leNat_map l]; rfl

omit [XHost] in
theorem word_chunk {bs : List (BitVec 8)} {ub : List UInt8} (hbs : bs = ub.map UInt8.toBitVec) {i : Nat}
    (hi : i < (ub.length + 7) / 8) :
    wordOfBytes .W64 ((bs.drop (8 * i)).take 8) = (chunk8 ub).getD i 0#64 := by
  rw [GenVar.chunk8_getD i ub hi]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_wordOfBytes (by rw [List.length_take]; exact Nat.min_le_left _ _), BitVec.toNat_ofNat, hbs,
    ← List.map_drop, ← List.map_take, leNat_map, Nat.mod_eq_of_lt (GenVar.leNat_take8_lt _)]

omit [XHost] in
theorem getD_drop8 (l : List (BitVec 8)) (k o : Nat) : (l.drop k).getD o 0#8 = l.getD (k + o) 0#8 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

omit [XHost] in
theorem leNat_take_succ : ∀ (l : List (BitVec 8)) (o : Nat), o < l.length →
    X86WP.Heap.leNat (l.take (o + 1)) = X86WP.Heap.leNat (l.take o) + 2 ^ (8 * o) * (l.getD o 0#8).toNat
  | [], o, h => absurd h (Nat.not_lt_zero _)
  | b :: l, 0, _ => by simp
  | b :: l, o + 1, h => by
    rw [List.take_succ_cons, List.take_succ_cons, X86WP.Heap.leNat_cons, X86WP.Heap.leNat_cons,
      leNat_take_succ l o (by simp at h; omega), List.getD_cons_succ, NatBytes.pow8_succ]
    simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

omit [XHost] in
theorem putW_byte {old : BitVec 64} {v : BitVec 8} {l : List (BitVec 8)} {o : Nat} (ho : o < l.length)
    (ho8 : o < 8) (hold : old.toNat = X86WP.Heap.leNat (l.take o)) (hv : v = l.getD o 0#8) :
    (putW old o .W8 v).toNat = X86WP.Heap.leNat (l.take (o + 1)) := by
  rw [toNat_putW old o .W8 v (by show o + 1 ≤ 8; omega), leNat_take_succ l o ho, ← hold, ← hv]
  have hlt : old.toNat < 2 ^ (8 * o) := by
    have := X86WP.Heap.leNat_lt (l.take o)
    rw [List.length_take, Nat.min_eq_left (by omega)] at this
    rw [hold]; exact this
  have hle : 2 ^ (8 * o) ≤ 2 ^ (8 * (o + Width.bytes .W8)) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt (by omega), Nat.zero_mul, Nat.add_zero, Nat.mul_comm]

omit [XHost] in
theorem shl3_toNat {r : BitVec 64} {q : Nat} (h : r.toNat = q) (hq : q < 2 ^ 60) : (r <<< 3).toNat = 8 * q := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, h]
  show q * 8 % 2 ^ 64 = 8 * q
  omega

omit [XHost] in
theorem mul8_toNat {r : BitVec 64} {i : Nat} (h : r.toNat = i) (hi : i < 2 ^ 60) : (r * 8#64).toNat = 8 * i := by
  rw [BitVec.toNat_mul, h, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem last_chunk {bs : List (BitVec 8)} {ub : List UInt8} (hbs : bs = ub.map UInt8.toBitVec) {w : BitVec 64}
    {n q : Nat} (hn : bs.length = n) (hq : q = n / 8) (hlt : 8 * q < n)
    (h : w.toNat = X86WP.Heap.leNat ((bs.drop (8 * q)).take (n - 8 * q))) :
    w = (chunk8 ub).getD q 0#64 := by
  have hub : ub.length = n := by rw [← hn, hbs, List.length_map]
  rw [GenVar.chunk8_getD q ub (by rw [hub]; omega)]
  apply BitVec.eq_of_toNat_eq
  have e1 : (bs.drop (8 * q)).take (n - 8 * q) = bs.drop (8 * q) :=
    List.take_of_length_le (by rw [List.length_drop]; omega)
  have e2 : (ub.drop (8 * q)).take 8 = ub.drop (8 * q) :=
    List.take_of_length_le (by rw [List.length_drop, hub]; omega)
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (GenVar.leNat_take8_lt _), e1, e2, hbs, ← List.map_drop, leNat_map]

open InternStr

end Str

end ConLecheX86.Prove.Store.GenChunkMk
