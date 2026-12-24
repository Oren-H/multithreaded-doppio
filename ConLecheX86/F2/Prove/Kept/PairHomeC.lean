import ConLecheX86.F2.Prove.Kept.PairHome
import ConLecheX86.F2.Prove.Kept.PairBound
import ConLecheX86.Prove.Store.Views

open Kraken.X64

open X86WP X86WP.Heap SepProp

namespace ConLecheX86.F2.Prove.Kept.PairHome

open ConLecheX86.Prove.Kept.Keep

/-- The log of the number of places. -/
def hLg : Nat := 24

/-- The second home. -/
structure HImg where
  base : BitVec 64
  ws : List (BitVec 64)
  num : Nat
  room : Nat

/-- Its places at the running number. -/
def HImg.tab (h : HImg) : List (Option (Key × Bool)) := places h.num h.ws

/-- **The second home holds the hash map.** -/
structure HRel (h : HImg) (m : Std.HashMap Key Bool) : Prop where
  len : h.ws.length = 2 * 2 ^ hLg
  wrap : h.base.toNat + 8 * h.ws.length < 2 ^ 64
  num_pos : 1 ≤ h.num
  num_lt : h.num < 2 ^ 32
  stamps : StampLe h.num h.ws
  byte : ByteLe h.ws
  keep : KeepRel (2 ^ hLg) (way hLg) h.tab m
  room : h.room + m.size = hBound

/-- Its cells: the room, the number, the area's address, the area. -/
def HCells (S : BitVec 64) (h : HImg) : SepProp :=
  ((S + 3856#64) ↦₃₂ BitVec.ofNat 32 h.room) ∗ ((S + 3860#64) ↦₃₂ BitVec.ofNat 32 h.num) ∗ ((S + 3864#64) ↦₆₄ h.base) ∗ (h.base ↦₆₄* h.ws)

/-! ## What the two words of a place say -/

section
variable {g a b tag : Nat} {k v : BitVec 64}

theorem place_empty (h : stamp v ≠ g) : placeAt g k v = none := ite_eq_right h

theorem place_hit (h : stamp v = g) (hk : k = keyW a b) (ht : v.toNat / 2 ^ 8 % 2 ^ 8 = tag) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    placeAt g k v = some (((a, b), tag), decide (v.toNat % 2 ^ 8 = 1)) := by
  have hw : k.toNat = a + 2 ^ 32 * b := by rw [hk]; unfold keyW; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold placeAt
  rw [ite_eq_left h, hw, ht, show (a + 2 ^ 32 * b) % 2 ^ 32 = a by omega, show (a + 2 ^ 32 * b) / 2 ^ 32 = b by omega]

theorem place_other (h : stamp v = g) (hne : k ≠ keyW a b ∨ v.toNat / 2 ^ 8 % 2 ^ 8 ≠ tag) : ∃ k' r, placeAt g k v = some (k', r) ∧ k' ≠ ((a, b), tag) := by
  refine ⟨_, _, ite_eq_left h, fun hc => ?_⟩
  simp only [Prod.mk.injEq] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  rcases hne with hne | hne
  · refine hne (BitVec.eq_of_toNat_eq ?_)
    have := k.isLt
    unfold keyW
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · exact hne h3
end

/-! ## A walk's end -/

variable {h : HImg} {m : Std.HashMap Key Bool} {k : Key} {d : Nat} {r : Bool}

/-- The words of the place that a walk stands at. -/
def HImg.word0 (h : HImg) (k : Key) (d : Nat) : BitVec 64 := h.ws.getD (2 * way hLg k d) 0#64
def HImg.word1 (h : HImg) (k : Key) (d : Nat) : BitVec 64 := h.ws.getD (2 * way hLg k d + 1) 0#64

theorem HRel.way_lt (hr : HRel h m) (k : Key) (d : Nat) : 2 * way hLg k d + 1 < h.ws.length := by
  have := (way_ok hLg).lt k d
  rw [hr.len]; omega

theorem HRel.tab_at (hr : HRel h m) (k : Key) (d : Nat) : h.tab.getD (way hLg k d) none = placeAt h.num (h.word0 k d) (h.word1 k d) := places_getD (hr.way_lt k d)

/-- Another entry: the walk goes on. -/
theorem HRel.next (hr : HRel h m) (ha : At h.tab (way hLg) k d) (h1 : stamp (h.word1 k d) = h.num)
    (h2 : h.word0 k d ≠ keyW k.1.1 k.1.2 ∨ (h.word1 k d).toNat / 2 ^ 8 % 2 ^ 8 ≠ k.2) : At h.tab (way hLg) k (d + 1) := by
  obtain ⟨k', r', h3, h4⟩ := place_other h1 h2
  exact at_next ha ⟨k', r', (hr.tab_at k d).trans h3, h4⟩

theorem size_lt (hr : HRel h m) : m.size < 2 ^ hLg := by
  have h1 := hr.room
  have h2 : hBound < 2 ^ hLg := by decide
  omega

/-- No walk goes beyond that many places. -/
theorem HRel.at_lt (hr : HRel h m) (ha : At h.tab (way hLg) k d) : d < 520 + 2 ^ hLg := KeepOK.at_lt hr.keep (way_ok hLg) (size_lt hr) ha

/-- **An empty place**: the pair is not in the table. -/
theorem HRel.miss (hr : HRel h m) (ha : At h.tab (way hLg) k d) (h1 : stamp (h.word1 k d) ≠ h.num) : m[k]? = none :=
  KeepOK.miss hr.keep ha ((hr.tab_at k d).trans (place_empty h1))

/-- The place of the pair. -/
theorem HRel.at_hit (hr : HRel h m) (h1 : stamp (h.word1 k d) = h.num) (h2 : h.word0 k d = keyW k.1.1 k.1.2) (h3 : (h.word1 k d).toNat / 2 ^ 8 % 2 ^ 8 = k.2)
    (h32 : k.1.1 < 2 ^ 32 ∧ k.1.2 < 2 ^ 32) : h.tab.getD (way hLg k d) none = some (k, decide ((h.word1 k d).toNat % 2 ^ 8 = 1)) :=
  (hr.tab_at k d).trans (place_hit h1 h2 h3 h32.1 h32.2)

/-- **The pair's place**: its answer. -/
theorem HRel.hit (hr : HRel h m) (h1 : stamp (h.word1 k d) = h.num) (h2 : h.word0 k d = keyW k.1.1 k.1.2) (h3 : (h.word1 k d).toNat / 2 ^ 8 % 2 ^ 8 = k.2)
    (h32 : k.1.1 < 2 ^ 32 ∧ k.1.2 < 2 ^ 32) : m[k]? = some (decide ((h.word1 k d).toNat % 2 ^ 8 = 1)) := KeepOK.hit hr.keep (hr.at_hit h1 h2 h3 h32)

/-- The answer's byte, as the look gives it back. -/
theorem HRel.byte_eq (hr : HRel h m) (k : Key) (d : Nat) : (h.word1 k d).toNat % 2 ^ 8 = (decide ((h.word1 k d).toNat % 2 ^ 8 = 1)).toNat := by
  have := hr.byte _ (hr.way_lt k d)
  change (h.word1 k d).toNat % 2 ^ 8 ≤ 1 at this
  by_cases h1 : (h.word1 k d).toNat % 2 ^ 8 = 1
  · rw [h1]; rfl
  · rw [show (h.word1 k d).toNat % 2 ^ 8 = 0 by omega]; rfl

/-! ## The write -/

/-- The entry `(k, r)` written at the place that a walk stands at; the room `room`. -/
def HImg.write (h : HImg) (k : Key) (d : Nat) (r : Bool) (room : Nat) : HImg :=
  { h with ws := (h.ws.set (2 * way hLg k d) (keyW k.1.1 k.1.2)).set (2 * way hLg k d + 1) (valW r k.2 h.num), room := room }

theorem HRel.write_tab (hr : HRel h m) (h32 : k.1.1 < 2 ^ 32 ∧ k.1.2 < 2 ^ 32) (ht : k.2 < 256) (room : Nat) :
    (h.write k d r room).tab = h.tab.set (way hLg k d) (some (k, r)) := by
  show places h.num ((h.ws.set (2 * way hLg k d) (keyW k.1.1 k.1.2)).set (2 * way hLg k d + 1) (valW r k.2 h.num)) = _
  rw [places_set _ _ (hr.way_lt k d), placeAt_put r h32.1 h32.2 ht hr.num_lt]; rfl

theorem HRel.write_ok (hr : HRel h m) (ht : k.2 < 256) {room : Nat} {m' : Std.HashMap Key Bool} (hk : KeepRel (2 ^ hLg) (way hLg) (h.write k d r room).tab m')
    (hs : room + m'.size = hBound) : HRel (h.write k d r room) m' := by
  have hl : (h.write k d r room).ws.length = h.ws.length := by show (List.set _ _ _).length = _; rw [List.length_set, List.length_set]
  exact ⟨hl.trans hr.len, by rw [hl]; exact hr.wrap, hr.num_pos, hr.num_lt, hr.stamps.set _ (Nat.le_of_eq (stamp_valW r ht hr.num_lt)) (hr.way_lt k d),
    hr.byte.set _ (by rw [byte_valW r ht hr.num_lt]; exact r.toNat_le) (hr.way_lt k d), hk, hs⟩

/-- **The pair is there: its answer is written over.** The room stays. -/
theorem HRel.over (hr : HRel h m) (ha : At h.tab (way hLg) k d) (h1 : stamp (h.word1 k d) = h.num) (h2 : h.word0 k d = keyW k.1.1 k.1.2) (h3 : (h.word1 k d).toNat / 2 ^ 8 % 2 ^ 8 = k.2)
    (h32 : k.1.1 < 2 ^ 32 ∧ k.1.2 < 2 ^ 32) (ht : k.2 < 256) (r : Bool) : HRel (h.write k d r h.room) (put hBound m k r) := by
  have hp := hr.at_hit h1 h2 h3 h32
  have hk := KeepRel.over (bound := hBound) hr.keep (way_ok hLg) ha hp r
  refine hr.write_ok ht (by rw [hr.write_tab h32 ht]; exact hk) ?_
  have hc : m.contains k = true := by rw [Std.HashMap.contains_eq_isSome_getElem?, show m[k]? = some _ from KeepOK.hit hr.keep hp]; rfl
  unfold put
  rw [ite_eq_right (by rw [hc]; simp), Std.HashMap.size_insert, ite_eq_left (Std.HashMap.mem_iff_contains.mpr hc)]
  exact hr.room

/-- **The pair is not there and there is room**: it takes the empty place, the room goes down by one. -/
theorem HRel.new (hr : HRel h m) (ha : At h.tab (way hLg) k d) (h1 : stamp (h.word1 k d) ≠ h.num) (hroom : 0 < h.room)
    (h32 : k.1.1 < 2 ^ 32 ∧ k.1.2 < 2 ^ 32) (ht : k.2 < 256) (r : Bool) : HRel (h.write k d r (h.room - 1)) (put hBound m k r) := by
  have hp : h.tab.getD (way hLg k d) none = none := (hr.tab_at k d).trans (place_empty h1)
  have hs := hr.room
  have hk := KeepRel.new (bound := hBound) hr.keep (way_ok hLg) ha hp (by omega) r
  refine hr.write_ok ht (by rw [hr.write_tab h32 ht]; exact hk) ?_
  have hn : ¬ k ∈ m := by
    intro hk
    have h2 := Std.HashMap.mem_iff_contains.mp hk
    rw [Std.HashMap.contains_eq_isSome_getElem?, hr.miss ha h1] at h2
    cases h2
  unfold put
  rw [ite_eq_right (by omega), Std.HashMap.size_insert, ite_eq_right hn]
  omega

/-! ## The number rises -/

/-- **The number goes up by one**: the table is the empty map's. -/
theorem HRel.rise (hr : HRel h m) (hn : h.num + 1 < 2 ^ 32) : HRel { h with num := h.num + 1, room := hBound } (∅ : Std.HashMap Key Bool) :=
  ⟨hr.len, hr.wrap, Nat.le_add_left 1 _, hn, hr.stamps.mono (Nat.le_succ _), hr.byte, rel_rise hr.len hr.stamps (Nat.lt_succ_self _), by rw [Std.HashMap.size_empty]; exact Nat.add_zero hBound⟩

end ConLecheX86.F2.Prove.Kept.PairHome
