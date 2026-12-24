import ConLecheX86.Prove.Kept.Keep
import ConLecheX86.F2.Store.GenWay

open Kraken.X64

namespace ConLecheX86.F2.Prove.Kept.PairHome

open ConLecheX86.Prove.Kept.Keep
open ConLecheX86.Prove.Store

/-- A pair and its tag. -/
abbrev Key := (Nat × Nat) × Nat

/-- The word of a pair. -/
def keyW (a b : Nat) : BitVec 64 := BitVec.ofNat 64 (a + 2 ^ 32 * b)

/-- The word of an answer. -/
def valW (r : Bool) (tag g : Nat) : BitVec 64 := BitVec.ofNat 64 (r.toNat + 2 ^ 8 * tag + 2 ^ 32 * g)

/-- The number of a place. -/
def stamp (v : BitVec 64) : Nat := v.toNat / 2 ^ 32

/-- **What a place says at the number `g`.** -/
def placeAt (g : Nat) (k v : BitVec 64) : Option (Key × Bool) :=
  if stamp v = g then some (((k.toNat % 2 ^ 32, k.toNat / 2 ^ 32), v.toNat / 2 ^ 8 % 2 ^ 8), decide (v.toNat % 2 ^ 8 = 1)) else none

/-- **The table at the number `g`.** -/
def places (g : Nat) (ws : List (BitVec 64)) : List (Option (Key × Bool)) :=
  (List.range (ws.length / 2)).map fun i => placeAt g (ws.getD (2 * i) 0#64) (ws.getD (2 * i + 1) 0#64)

/-- No number is above `g`. -/
def StampLe (g : Nat) (ws : List (BitVec 64)) : Prop := ∀ i, 2 * i + 1 < ws.length → stamp (ws.getD (2 * i + 1) 0#64) ≤ g

theorem valW_toNat (r : Bool) {tag g : Nat} (ht : tag < 256) (hg : g < 2 ^ 32) : (valW r tag g).toNat = r.toNat + 2 ^ 8 * tag + 2 ^ 32 * g := by
  have := r.toNat_le
  unfold valW
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem stamp_valW (r : Bool) {tag g : Nat} (ht : tag < 256) (hg : g < 2 ^ 32) : stamp (valW r tag g) = g := by
  have := r.toNat_le
  unfold stamp
  rw [valW_toNat r ht hg]; omega

/-- **An entry reads back.** -/
theorem placeAt_put {a b tag g : Nat} (r : Bool) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (ht : tag < 256) (hg : g < 2 ^ 32) :
    placeAt g (keyW a b) (valW r tag g) = some (((a, b), tag), r) := by
  have hr := r.toNat_le
  have hk : (keyW a b).toNat = a + 2 ^ 32 * b := by unfold keyW; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold placeAt
  rw [ite_eq_left (stamp_valW r ht hg), hk, valW_toNat r ht hg, show (a + 2 ^ 32 * b) % 2 ^ 32 = a by omega, show (a + 2 ^ 32 * b) / 2 ^ 32 = b by omega,
    show (r.toNat + 2 ^ 8 * tag + 2 ^ 32 * g) / 2 ^ 8 % 2 ^ 8 = tag by omega, show (r.toNat + 2 ^ 8 * tag + 2 ^ 32 * g) % 2 ^ 8 = r.toNat by omega]
  cases r <;> rfl

theorem places_length (g : Nat) (ws : List (BitVec 64)) : (places g ws).length = ws.length / 2 := by unfold places; rw [List.length_map, List.length_range]

theorem places_getD {g i : Nat} {ws : List (BitVec 64)} (hi : 2 * i + 1 < ws.length) :
    (places g ws).getD i none = placeAt g (ws.getD (2 * i) 0#64) (ws.getD (2 * i + 1) 0#64) := by
  unfold places
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

theorem getD_set2 {ws : List (BitVec 64)} {i j : Nat} (k v : BitVec 64) (hi : 2 * i + 1 < ws.length) :
    ((ws.set (2 * i) k).set (2 * i + 1) v).getD j 0#64 = if j = 2 * i + 1 then v else if j = 2 * i then k else ws.getD j 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set, List.getElem?_set, List.getD_eq_getElem?_getD, List.length_set]
  by_cases h1 : j = 2 * i + 1
  · subst h1; rw [ite_eq_left rfl, ite_eq_left hi, ite_eq_left rfl]; rfl
  · rw [ite_eq_right (Ne.symm h1), ite_eq_right h1]
    by_cases h2 : j = 2 * i
    · subst h2; rw [ite_eq_left rfl, ite_eq_left (by omega), ite_eq_left rfl]; rfl
    · rw [ite_eq_right (Ne.symm h2), ite_eq_right h2]

/-- **Two words written are one place written.** -/
theorem places_set {g i : Nat} {ws : List (BitVec 64)} (k v : BitVec 64) (hi : 2 * i + 1 < ws.length) :
    places g ((ws.set (2 * i) k).set (2 * i + 1) v) = (places g ws).set i (placeAt g k v) := by
  apply List.ext_getElem?
  intro j
  have hl : ((ws.set (2 * i) k).set (2 * i + 1) v).length = ws.length := by rw [List.length_set, List.length_set]
  have hpl := places_length g ws
  rw [List.getElem?_set]
  unfold places
  rw [hl, List.getElem?_map, List.getElem?_map]
  by_cases hj : j < ws.length / 2
  · rw [List.getElem?_range hj]
    simp only [Option.map_some, getD_set2 k v hi, List.length_map, List.length_range]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_right (show ¬ 2 * i = 2 * i + 1 by omega), ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left hj]
    · rw [ite_eq_right (show ¬ 2 * j = 2 * i + 1 by omega), ite_eq_right (show ¬ 2 * j = 2 * i by omega), ite_eq_right (show ¬ 2 * j + 1 = 2 * i + 1 by omega),
        ite_eq_right (show ¬ 2 * j + 1 = 2 * i by omega), ite_eq_right hij]
  · have hn : (List.range (ws.length / 2))[j]? = none := by rw [List.getElem?_eq_none_iff, List.length_range]; omega
    rw [hn]
    simp only [Option.map_none, List.length_map, List.length_range]
    rw [ite_eq_right (show ¬ i = j by omega)]

/-- **A step of the number empties the table.** -/
theorem places_rise {g : Nat} {ws : List (BitVec 64)} (h : StampLe g ws) {g' : Nat} (hg : g < g') : places g' ws = List.replicate (ws.length / 2) none := by
  apply List.ext_getElem (by rw [places_length, List.length_replicate])
  intro i h1 h2
  rw [places_length] at h1
  have h3 := places_getD (g := g') (i := i) (ws := ws) (by omega)
  have h4 := h i (by omega)
  rw [show placeAt g' (ws.getD (2 * i) 0#64) (ws.getD (2 * i + 1) 0#64) = none from ite_eq_right (by omega), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [places_length]; exact h1), Option.getD_some] at h3
  rw [h3, List.getElem_replicate]

theorem StampLe.mono {g g' : Nat} {ws : List (BitVec 64)} (h : StampLe g ws) (hg : g ≤ g') : StampLe g' ws := fun i hi => Nat.le_trans (h i hi) hg

theorem StampLe.set {g i : Nat} {ws : List (BitVec 64)} (h : StampLe g ws) (k : BitVec 64) {v : BitVec 64} (hv : stamp v ≤ g) (hi : 2 * i + 1 < ws.length) :
    StampLe g ((ws.set (2 * i) k).set (2 * i + 1) v) := by
  intro j hj
  rw [List.length_set, List.length_set] at hj
  rw [getD_set2 k v hi]
  split
  · exact hv
  · rw [ite_eq_right (by omega)]; exact h j hj

/-- The memory of a fresh region. -/
theorem StampLe.zero (g n : Nat) : StampLe g (List.replicate n 0#64) := by
  intro i _
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> exact Nat.zero_le _

/-! ## The path -/

/-- The first home: by the nodes' own places, so that pairs made together lie together. -/
def near (lg : Nat) (k : Key) : Nat := (k.1.1 + 4 * k.1.2) / 4 % 2 ^ lg

/-- The home `i` from 1 on: a fold of the number and the pair's word. -/
def hash (lg : Nat) (k : Key) (i : Nat) : Nat := (HC * foldW (BitVec.ofNat 64 i) (keyW k.1.1 k.1.2)).toNat / 2 ^ (64 - lg)

/-- The homes. -/
def home (lg : Nat) (k : Key) (i : Nat) : Nat := if i = 0 then near lg k else hash lg k i

/-- **The path of a pair**: 8 places from each of the homes 0 to 64 on, from home 65 on round the table. The tag is not in it: two entries of one pair stand on one path. -/
def way (lg : Nat) (k : Key) : Nat → Nat := ConLecheX86.Prove.Store.path (2 ^ lg) (home lg k)

/-- **The path meets every place.** -/
theorem way_ok (lg : Nat) : WayOK (2 ^ lg) (520 + 2 ^ lg) (way lg) :=
  ⟨fun k d => ConLecheX86.Prove.Store.path_lt (home := home lg k) (Nat.two_pow_pos lg) d, fun k _ hi => ConLecheX86.Prove.Store.path_meets (home := home lg k) hi⟩

theorem hash_lt {lg : Nat} (hl : lg ≤ 64) (k : Key) (i : Nat) : hash lg k i < 2 ^ lg := by
  unfold hash
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show lg + (64 - lg) = 64 by omega]
  exact BitVec.isLt _

/-- **The first place.** -/
theorem way_zero (lg : Nat) (k : Key) : way lg k 0 = near lg k := by
  show home lg k 0 % 2 ^ lg = _
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))

/-- **One place on**: inside a home's places, and behind the last home. -/
theorem way_on {lg : Nat} {k : Key} {n : Nat} (hn : (n + 1) % 8 ≠ 0 ∨ 528 ≤ n + 1) : way lg k (n + 1) = (way lg k n + 1) % 2 ^ lg :=
  ConLecheX86.Prove.Store.path_on (home := home lg k) hn

/-- **The next home**, 65 times. -/
theorem way_far {lg : Nat} (hl : lg ≤ 64) {k : Key} {n : Nat} (h8 : (n + 1) % 8 = 0) (hn : n + 1 < 528) : way lg k (n + 1) = hash lg k ((n + 1) / 8) := by
  have h1 : ConLecheX86.Hand.Prove.Store.HotSeq.placeOf (n + 1) = (n + 1) / 8 := Nat.min_eq_left (by omega)
  rw [show way lg k (n + 1) = home lg k (ConLecheX86.Hand.Prove.Store.HotSeq.placeOf (n + 1)) % 2 ^ lg from ConLecheX86.Prove.Store.path_far (home := home lg k) h8 hn, h1]
  unfold home
  rw [ite_eq_right (by omega), Nat.mod_eq_of_lt (hash_lt hl k _)]

/-- Every answer's byte is 0 or 1. -/
def ByteLe (ws : List (BitVec 64)) : Prop := ∀ i, 2 * i + 1 < ws.length → (ws.getD (2 * i + 1) 0#64).toNat % 2 ^ 8 ≤ 1

theorem byte_valW (r : Bool) {tag g : Nat} (ht : tag < 256) (hg : g < 2 ^ 32) : (valW r tag g).toNat % 2 ^ 8 = r.toNat := by
  have := r.toNat_le
  rw [valW_toNat r ht hg]; omega

theorem ByteLe.set {i : Nat} {ws : List (BitVec 64)} (h : ByteLe ws) (k : BitVec 64) {v : BitVec 64} (hv : v.toNat % 2 ^ 8 ≤ 1) (hi : 2 * i + 1 < ws.length) :
    ByteLe ((ws.set (2 * i) k).set (2 * i + 1) v) := by
  intro j hj
  rw [List.length_set, List.length_set] at hj
  rw [getD_set2 k v hi]
  split
  · exact hv
  · rw [ite_eq_right (by omega)]; exact h j hj

theorem ByteLe.zero (n : Nat) : ByteLe (List.replicate n 0#64) := by
  intro i _
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> exact Nat.zero_le _

/-- **Behind a step of the number** the table is the empty map's. -/
theorem rel_rise {lg g g' : Nat} {ws : List (BitVec 64)} (hl : ws.length = 2 * 2 ^ lg) (h : StampLe g ws) (hg : g < g') :
    KeepRel (2 ^ lg) (way lg) (places g' ws) (∅ : Std.HashMap Key Bool) := by
  rw [places_rise h hg, show ws.length / 2 = 2 ^ lg by omega]
  exact KeepRel.empty _ _

end ConLecheX86.F2.Prove.Kept.PairHome
