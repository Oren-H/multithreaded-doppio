import ConLecheX86.Prove.Store.MakerTail
import ConLecheX86.Prove.Store.FixMakers
import ConLecheX86Text.Pa1
import X86WP.Loop.Tactic
import ConLecheX86.Prove.Store.WordsSub

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Store.MkLList

/-- The image with the arena words `L` (same top, limit and tables). -/
def withWs (img : StoreImg) (L : List (BitVec 64)) : StoreImg := { img with ws := L }

@[simp] theorem withWs_ws (img : StoreImg) (L : List (BitVec 64)) : (withWs img L).ws = L := rfl
@[simp] theorem withWs_top (img : StoreImg) (L : List (BitVec 64)) : (withWs img L).top = img.top := rfl
@[simp] theorem withWs_limit (img : StoreImg) (L : List (BitVec 64)) : (withWs img L).limit = img.limit := rfl

/-- The `lp` bit of the list (`hdrOf`'s `us.any`), over the first `i` handles. -/
def lpOf (st : Store) (hs : List (BitVec 32)) : Bool := hs.any (fun h => (st.hdrD h.toNat).lp)

variable [XHost]

/-! ## Indices and bounds in the forms the stepper leaves -/

omit [XHost] in
theorem n32_of_shr {r : BitVec 64} {n : Nat} (hr : r.toNat = n) (hz : r >>> 32 = 0#64) : n < 2 ^ 32 := by
  have h := congrArg BitVec.toNat hz
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hr] at h
  simp at h
  omega

omit [XHost] in
theorem rcx_toNat {r : BitVec 64} {n : Nat} (hr : r.toNat = n) (hn : n < 2 ^ 32) :
    ((r + 1#64) >>> 1).toNat = (n + 1) / 2 := by
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, hr, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem rdx_toNat {r : BitVec 64} {n : Nat} (hr : r.toNat = n) (hn : n < 2 ^ 32) :
    ((r + 1#64) >>> 1 + 2#64).toNat = 2 + (n + 1) / 2 := by
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, hr, BitVec.toNat_ofNat]
  omega

/-! ## The words above the top -/

omit [XHost] in
theorem getD_map32 (hs : List (BitVec 32)) (j : Nat) :
    (hs.map (·.toNat)).getD j 0 = (hs.getD j 0#32).toNat := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases hs[j]? <;> rfl

/-! ## The candidate -/

omit [XHost] in
/-- The level list's pairs, word by word (an absent handle reads `0`). -/
theorem pairs_getD_pack : ∀ (l : List Nat) (m : Nat), m < (l.length + 1) / 2 →
    (pairs l).getD m 0#64 = pack (l.getD (2 * m) 0) (l.getD (2 * m + 1) 0)
  | [], m, hm => by simp at hm
  | [a], m, hm => by
    simp only [List.length_cons, List.length_nil] at hm
    have hm0 : m = 0 := by omega
    subst hm0
    rfl
  | a :: b :: r, m, hm => by
    match m with
    | 0 => rfl
    | m + 1 =>
      have e1 : (a :: b :: r).getD (2 * (m + 1)) 0 = r.getD (2 * m) 0 := by
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, List.getD_cons_succ, List.getD_cons_succ]
      have e2 : (a :: b :: r).getD (2 * (m + 1) + 1) 0 = r.getD (2 * m + 1) 0 := by
        rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by omega, List.getD_cons_succ, List.getD_cons_succ]
      rw [e1, e2, ← pairs_getD_pack r m (by simp only [List.length_cons] at hm; omega)]
      show (pack a b :: pairs r).getD (m + 1) 0#64 = _
      rw [List.getD_cons_succ]

/-! ## The loop body -/

omit [XHost] in
theorem lpOf_take_succ (st : Store) {hs : List (BitVec 32)} {i : Nat} (hi : i < hs.length) :
    lpOf st (hs.take (i + 1)) = (lpOf st (hs.take i) || (st.hdrD (hs.getD i 0#32).toNat).lp) := by
  unfold lpOf
  rw [List.take_add_one, List.any_append, List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]
  simp

omit [XHost] in
theorem ult_succ {r q : BitVec 64} {i n : Nat} (hr : r.toNat = i) (hq : q.toNat = n) (hi : i < 2 ^ 32) :
    (r + 1#64).ult q = decide (i + 1 < n) := by
  have h1 : (r + 1#64).toNat = i + 1 := by rw [BitVec.toNat_add, hr, BitVec.toNat_ofNat]; omega
  simp only [BitVec.ult, h1, hq]

omit [XHost] in
theorem rax_succ {r : BitVec 64} {i : Nat} (hr : r.toNat = i) (hi : i < 2 ^ 32) : (r + 1#64).toNat = i + 1 := by
  rw [BitVec.toNat_add, hr, BitVec.toNat_ofNat]; omega

end ConLecheX86.Prove.Store.MkLList
