import X86WP.Heap.Store

open Kraken.X64

open X86WP.Heap

namespace ConLecheX86.Prove.Walk

def WHC : BitVec 64 := 11400714819323198485#64

/-- Slots per kind (2^16) and words per kind (2^17); the whole area (16 kinds). -/
abbrev kSlots : Nat := 2 ^ 16
abbrev kWords : Nat := 2 ^ 17
abbrev aSlots : Nat := 16 * kSlots
abbrev aWords : Nat := 16 * kWords

/-- The slot of a key in its kind: the top 16 bits of `key * HC` (the text's `((key * HC) >> 44) & -16` is the
byte offset `16 * slotOf key`). -/
def slotOf (key : BitVec 64) : Nat := (key * WHC).toNat / 2 ^ 48

theorem slotOf_lt (key : BitVec 64) : slotOf key < kSlots := by
  unfold slotOf kSlots
  have := (key * WHC).isLt
  omega

/-- The area slot of slot `i` of kind `k`. -/
abbrev kslot (k i : Nat) : Nat := k * kSlots + i

/-- Area slot `j`: the key (word `2j`). -/
def wKey (ws : List (BitVec 64)) (j : Nat) : BitVec 64 := ws.getD (2 * j) 0#64
/-- Area slot `j`: the stamp (the low half of word `2j + 1`). -/
def wGen (ws : List (BitVec 64)) (j : Nat) : BitVec 32 := (ws.getD (2 * j + 1) 0#64).setWidth 32
/-- Area slot `j`: the result (the high half of word `2j + 1`). -/
def wRes (ws : List (BitVec 64)) (j : Nat) : BitVec 32 := ((ws.getD (2 * j + 1) 0#64) >>> 32).setWidth 32

/-- **The memo of kind `k` holds `P`**: every live slot (stamp = `gen`) of kind `k` satisfies `P key res`. -/
def MemoOK (P : BitVec 64 → BitVec 32 → Prop) (k : Nat) (gen : BitVec 32) (ws : List (BitVec 64)) : Prop :=
  ∀ i, i < kSlots → wGen ws (kslot k i) = gen → P (wKey ws (kslot k i)) (wRes ws (kslot k i))

/-- **(WG)**: no slot of the area carries a stamp above the generation. -/
def StampsLe (gen : BitVec 32) (ws : List (BitVec 64)) : Prop :=
  ∀ j, j < aSlots → (wGen ws j).toNat ≤ gen.toNat

/-- Every slot outside kind `k` is dead at `gen` (what a walk of kind `k` leaves to the enclosing walk). -/
def DeadExcept (k : Nat) (gen : BitVec 32) (ws : List (BitVec 64)) : Prop :=
  ∀ j, j < aSlots → j / kSlots ≠ k → (wGen ws j).toNat < gen.toNat

/-- The words a put of `(key, gen, res)` at area slot `j` leaves, in the text's order: the 8-byte key store at
`+0`, the 4-byte stamp store at `+8`, the 4-byte result store at `+12` (`lift_go__out`, `abs_go__out`,
`inst_rev_go_m`'s out block). -/
def wPut (ws : List (BitVec 64)) (j : Nat) (key : BitVec 64) (gen res : BitVec 32) : List (BitVec 64) :=
  let ws1 := ws.set (2 * j) key
  let ws2 := ws1.set (2 * j + 1) (putW (ws1.getD (2 * j + 1) 0#64) 0 .W32 gen)
  ws2.set (2 * j + 1) (putW (ws2.getD (2 * j + 1) 0#64) 4 .W32 res)

/-- What walk_wrap leaves: every stamp (the low half of every odd word) is 0, every other byte kept. -/
def clearStamps (ws : List (BitVec 64)) : List (BitVec 64) :=
  ws.mapIdx (fun n w => if n % 2 = 1 then putW w 0 .W32 0#32 else w)

/-! ## Pure facts of the slot words -/

theorem getD_set_ne {α : Type} (l : List α) {i j : Nat} (v d : α) (h : i ≠ j) :
    (l.set i v).getD j d = l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

theorem getD_set_same {α : Type} (l : List α) {j : Nat} (v d : α) (h : j < l.length) :
    (l.set j v).getD j d = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some]

theorem length_wPut (ws : List (BitVec 64)) (j : Nat) (key : BitVec 64) (gen res : BitVec 32) :
    (wPut ws j key gen res).length = ws.length := by
  simp [wPut]

/-- The low half of `putW x 0 W32 g` is `g`. -/
theorem lo_putW0 (x : BitVec 64) (g : BitVec 32) : (putW x 0 .W32 g).setWidth 32 = g := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, toNat_putW x 0 .W32 g (by decide)]
  simp only [Width.bytes, Nat.mul_zero, Nat.pow_zero, Nat.mod_one, Nat.mul_one, Nat.zero_add]
  have := g.isLt
  show (g.toNat + x.toNat / 2 ^ 32 * 2 ^ 32) % 2 ^ 32 = g.toNat
  rw [Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (by simpa using g.isLt)

/-- The high half of `putW x 0 W32 g` is the high half of `x`. -/
theorem hi_putW0 (x : BitVec 64) (g : BitVec 32) :
    ((putW x 0 .W32 g) >>> 32).setWidth 32 = (x >>> 32).setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
    toNat_putW x 0 .W32 g (by decide)]
  simp only [Width.bytes, Nat.mul_zero, Nat.pow_zero, Nat.mod_one, Nat.mul_one, Nat.zero_add,
    Nat.shiftRight_eq_div_pow]
  have hg := g.isLt
  have e : (g.toNat + x.toNat / 2 ^ 32 * 2 ^ 32) / 2 ^ 32 = x.toNat / 2 ^ 32 := by
    rw [Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (by simpa using hg), Nat.zero_add]
  rw [e]

/-- The low half of `putW x 4 W32 r` is the low half of `x`. -/
theorem lo_putW4 (x : BitVec 64) (r : BitVec 32) : (putW x 4 .W32 r).setWidth 32 = x.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, toNat_putW x 4 .W32 r (by decide)]
  simp only [Width.bytes]
  have hx := x.isLt
  have e1 : x.toNat / 2 ^ 64 = 0 := Nat.div_eq_of_lt hx
  show (x.toNat % 2 ^ 32 + r.toNat * 2 ^ 32 + x.toNat / 2 ^ 64 * 2 ^ 64) % 2 ^ 32 = x.toNat % 2 ^ 32
  rw [e1, Nat.zero_mul, Nat.add_zero, Nat.add_mul_mod_self_right, Nat.mod_mod]

/-- The high half of `putW x 4 W32 r` is `r`. -/
theorem hi_putW4 (x : BitVec 64) (r : BitVec 32) : ((putW x 4 .W32 r) >>> 32).setWidth 32 = r := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, toNat_putW x 4 .W32 r (by decide)]
  simp only [Width.bytes, Nat.shiftRight_eq_div_pow]
  have hx := x.isLt
  have hr := r.isLt
  have e1 : x.toNat / 2 ^ 64 = 0 := Nat.div_eq_of_lt hx
  show (x.toNat % 2 ^ 32 + r.toNat * 2 ^ 32 + x.toNat / 2 ^ 64 * 2 ^ 64) / 2 ^ 32 % 2 ^ 32 = r.toNat
  rw [e1, Nat.zero_mul, Nat.add_zero, Nat.add_mul_div_right _ _ (by decide),
    Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.zero_add]
  exact Nat.mod_eq_of_lt hr

theorem wKey_wPut_same (ws : List (BitVec 64)) (j : Nat) (key : BitVec 64) (gen res : BitVec 32)
    (hj : 2 * j + 1 < ws.length) : wKey (wPut ws j key gen res) j = key := by
  unfold wKey wPut
  simp only
  rw [getD_set_ne _ _ _ (by omega), getD_set_ne _ _ _ (by omega), getD_set_same _ _ _ (by omega)]

theorem wGen_wPut_same (ws : List (BitVec 64)) (j : Nat) (key : BitVec 64) (gen res : BitVec 32)
    (hj : 2 * j + 1 < ws.length) : wGen (wPut ws j key gen res) j = gen := by
  unfold wGen wPut
  simp only
  rw [getD_set_same _ _ _ (by simp; omega), lo_putW4, getD_set_same _ _ _ (by simp; omega), lo_putW0]

theorem wRes_wPut_same (ws : List (BitVec 64)) (j : Nat) (key : BitVec 64) (gen res : BitVec 32)
    (hj : 2 * j + 1 < ws.length) : wRes (wPut ws j key gen res) j = res := by
  unfold wRes wPut
  simp only
  rw [getD_set_same _ _ _ (by simp; omega), hi_putW4]

theorem wPut_getD_ne (ws : List (BitVec 64)) (j : Nat) (key : BitVec 64) (gen res : BitVec 32) {n : Nat}
    (hn : n ≠ 2 * j) (hn' : n ≠ 2 * j + 1) : (wPut ws j key gen res).getD n 0#64 = ws.getD n 0#64 := by
  unfold wPut
  simp only
  rw [getD_set_ne _ _ _ (Ne.symm hn'), getD_set_ne _ _ _ (Ne.symm hn'), getD_set_ne _ _ _ (Ne.symm hn)]

theorem wKey_wPut_ne (ws : List (BitVec 64)) {j j' : Nat} (key : BitVec 64) (gen res : BitVec 32)
    (h : j' ≠ j) : wKey (wPut ws j key gen res) j' = wKey ws j' := by
  unfold wKey; exact wPut_getD_ne _ _ _ _ _ (by omega) (by omega)

theorem wGen_wPut_ne (ws : List (BitVec 64)) {j j' : Nat} (key : BitVec 64) (gen res : BitVec 32)
    (h : j' ≠ j) : wGen (wPut ws j key gen res) j' = wGen ws j' := by
  unfold wGen; rw [wPut_getD_ne _ _ _ _ _ (by omega) (by omega)]

theorem wRes_wPut_ne (ws : List (BitVec 64)) {j j' : Nat} (key : BitVec 64) (gen res : BitVec 32)
    (h : j' ≠ j) : wRes (wPut ws j key gen res) j' = wRes ws j' := by
  unfold wRes; rw [wPut_getD_ne _ _ _ _ _ (by omega) (by omega)]

/-! ## The view lemmas: hit, put, bump, wrap, monotonicity -/

/-- **walk_get**: a hit (the slot's key is the key, its stamp the generation) returns a result that satisfies `P`. -/
theorem memo_hit {P : BitVec 64 → BitVec 32 → Prop} {k : Nat} {gen : BitVec 32} {ws : List (BitVec 64)}
    (hm : MemoOK P k gen ws) {i : Nat} (hi : i < kSlots) {key : BitVec 64}
    (hk : wKey ws (kslot k i) = key) (hg : wGen ws (kslot k i) = gen) : P key (wRes ws (kslot k i)) := by
  subst hk; exact hm i hi hg

/-- **walk_put** keeps the walk's memo when the put entry satisfies `P`. -/
theorem memo_put {P : BitVec 64 → BitVec 32 → Prop} {k : Nat} {gen : BitVec 32} {ws : List (BitVec 64)}
    (hm : MemoOK P k gen ws) (hlen : ws.length = aWords) (hk16 : k < 16) {i : Nat} (hi : i < kSlots)
    {key : BitVec 64} {res : BitVec 32} (hp : P key res) :
    MemoOK P k gen (wPut ws (kslot k i) key gen res) := by
  intro i' hi' hg
  have hj : 2 * kslot k i + 1 < ws.length := by rw [hlen]; simp only [kslot, kSlots, aWords, kWords] at *; omega
  by_cases e : i' = i
  · subst e
    rw [wKey_wPut_same _ _ _ _ _ hj, wRes_wPut_same _ _ _ _ _ hj]; exact hp
  · have ne : kslot k i' ≠ kslot k i := by simp only [kslot]; omega
    rw [wGen_wPut_ne _ _ _ _ ne] at hg
    rw [wKey_wPut_ne _ _ _ _ ne, wRes_wPut_ne _ _ _ _ ne]
    exact hm i' hi' hg

/-- **walk_put** keeps (WG): it writes the current stamp. -/
theorem stamps_put {gen : BitVec 32} {ws : List (BitVec 64)} (hs : StampsLe gen ws) (j : Nat) (hj : 2 * j + 1 < ws.length)
    (key : BitVec 64) (res : BitVec 32) : StampsLe gen (wPut ws j key gen res) := by
  intro j' hj'
  by_cases e : j' = j
  · subst e; rw [wGen_wPut_same _ _ _ _ _ hj]; exact Nat.le_refl _
  · rw [wGen_wPut_ne _ _ _ _ e]; exact hs j' hj'

/-- A put into kind `k` keeps every other kind dead. -/
theorem deadExcept_put {k : Nat} {gen : BitVec 32} {ws : List (BitVec 64)} (hd : DeadExcept k gen ws)
    {i : Nat} (hi : i < kSlots) (key : BitVec 64) (res : BitVec 32) :
    DeadExcept k gen (wPut ws (kslot k i) key gen res) := by
  intro j hj hk
  have ne : j ≠ kslot k i := by
    intro e; apply hk; subst e; simp only [kslot]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide),
      Nat.div_eq_of_lt hi, Nat.zero_add]
  rw [wGen_wPut_ne _ _ _ _ ne]; exact hd j hj hk

/-- **walk_begin, no carry**: from (WG) at `g`, every kind's memo holds every `P` at `g + 1`, (WG) holds at `g + 1`,
and every slot is dead at `g + 1`. -/
theorem memo_bump {g : BitVec 32} {ws : List (BitVec 64)} (hs : StampsLe g ws) (hnc : g.toNat + 1 < 2 ^ 32) :
    (∀ P k, k < 16 → MemoOK P k (g + 1#32) ws) ∧ StampsLe (g + 1#32) ws ∧
      (∀ k, DeadExcept k (g + 1#32) ws) := by
  have e : (g + 1#32).toNat = g.toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨?_, ?_, ?_⟩
  · intro P k hk i hi hg
    have := hs (kslot k i) (by simp only [kslot, kSlots, aSlots] at *; omega)
    rw [hg, e] at this; omega
  · intro j hj; have := hs j hj; rw [e]; omega
  · intro k j hj _; have := hs j hj; rw [e]; omega

theorem length_clearStamps (ws : List (BitVec 64)) : (clearStamps ws).length = ws.length := by
  simp [clearStamps]

theorem wGen_clearStamps (ws : List (BitVec 64)) {j : Nat} (hj : 2 * j + 1 < ws.length) :
    wGen (clearStamps ws) j = 0#32 := by
  unfold wGen clearStamps
  rw [List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
  have : ws[2 * j + 1]? = some (ws[2 * j + 1]'hj) := List.getElem?_eq_getElem hj
  rw [this]
  simp only [Option.map_some, Option.getD_some]
  rw [if_pos (by omega), lo_putW0]

/-- **walk_begin, carry** (after walk_wrap: every stamp 0, the generation 1): every memo holds every `P`, (WG)
holds, every slot is dead. -/
theorem memo_wrap {ws : List (BitVec 64)} (hlen : ws.length = aWords) :
    (∀ P k, k < 16 → MemoOK P k 1#32 (clearStamps ws)) ∧ StampsLe 1#32 (clearStamps ws) ∧
      (∀ k, DeadExcept k 1#32 (clearStamps ws)) := by
  have z : ∀ j, j < aSlots → wGen (clearStamps ws) j = 0#32 := fun j hj =>
    wGen_clearStamps ws (by rw [hlen]; simp only [aSlots, aWords, kSlots, kWords] at *; omega)
  refine ⟨?_, ?_, ?_⟩
  · intro P k hk i hi hg
    rw [z _ (by simp only [kslot, kSlots, aSlots] at *; omega)] at hg
    exact absurd hg (by decide)
  · intro j hj; rw [z j hj]; decide
  · intro k j hj _; rw [z j hj]; decide

/-- A weaker predicate holds of a memo that holds a stronger one. -/
theorem MemoOK.mono {P Q : BitVec 64 → BitVec 32 → Prop} {k : Nat} {gen : BitVec 32} {ws : List (BitVec 64)}
    (hm : MemoOK P k gen ws) (hpq : ∀ key res, P key res → Q key res) : MemoOK Q k gen ws :=
  fun i hi hg => hpq _ _ (hm i hi hg)

/-! ## What an inner walk leaves of another kind's live slots -/

/-- **The live slots of kind `k` at `(gen', ws')` were live at `(gen, ws)`, with the same key and result.** A walk
of kind `k'` leaves this for every other kind `k`: an enclosing walk of kind `k` keeps its memo invariant across
the call (`MemoOK.liveFrom`), whatever the inner walk did to the generation (a bump or a wrap kills slots, a put
writes kind `k'` only). -/
def LiveFrom (k : Nat) (gen : BitVec 32) (ws : List (BitVec 64)) (gen' : BitVec 32) (ws' : List (BitVec 64)) :
    Prop :=
  ∀ i, i < kSlots → wGen ws' (kslot k i) = gen' →
    wGen ws (kslot k i) = gen ∧ wKey ws' (kslot k i) = wKey ws (kslot k i) ∧ wRes ws' (kslot k i) = wRes ws (kslot k i)

theorem LiveFrom.refl (k : Nat) (gen : BitVec 32) (ws : List (BitVec 64)) : LiveFrom k gen ws gen ws :=
  fun _ _ hg => ⟨hg, rfl, rfl⟩

theorem LiveFrom.trans {k : Nat} {g0 g1 g2 : BitVec 32} {w0 w1 w2 : List (BitVec 64)}
    (h1 : LiveFrom k g0 w0 g1 w1) (h2 : LiveFrom k g1 w1 g2 w2) : LiveFrom k g0 w0 g2 w2 := by
  intro i hi hg
  obtain ⟨a1, a2, a3⟩ := h2 i hi hg
  obtain ⟨b1, b2, b3⟩ := h1 i hi a1
  exact ⟨b1, a2.trans b2, a3.trans b3⟩

theorem kslot_ne {k k' i i' : Nat} (hk : k ≠ k') (hi : i < kSlots) (hi' : i' < kSlots) : kslot k i ≠ kslot k' i' := by
  unfold kslot
  simp only [kSlots] at *
  intro e
  apply hk
  omega

/-- A put into kind `k'` keeps every other kind's `LiveFrom`. -/
theorem LiveFrom.put_ne {k k' : Nat} {gen gen' : BitVec 32} {ws ws' : List (BitVec 64)}
    (hl : LiveFrom k gen ws gen' ws') (hk : k ≠ k') {i' : Nat} (hi' : i' < kSlots) (key : BitVec 64)
    (g res : BitVec 32) : LiveFrom k gen ws gen' (wPut ws' (kslot k' i') key g res) := by
  intro i hi hg
  have hne := kslot_ne hk hi hi'
  rw [wGen_wPut_ne _ _ _ _ hne] at hg
  rw [wKey_wPut_ne _ _ _ _ hne, wRes_wPut_ne _ _ _ _ hne]
  exact hl i hi hg

/-- After a bump without carry no slot is live (every stamp is at most the old generation). -/
theorem LiveFrom.bump {k : Nat} (hk : k < 16) {g : BitVec 32} {ws : List (BitVec 64)} (hs : StampsLe g ws)
    (hnc : g.toNat + 1 < 2 ^ 32) : LiveFrom k g ws (g + 1#32) ws := by
  intro i hi hg
  have e : (g + 1#32).toNat = g.toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have := hs (kslot k i) (by unfold kslot aSlots kSlots at *; omega)
  rw [hg, e] at this
  omega

/-- After a wrap no slot is live (every stamp 0, the generation 1). -/
theorem LiveFrom.wrap {k : Nat} (hk : k < 16) {g : BitVec 32} {ws : List (BitVec 64)} (hlen : ws.length = aWords) :
    LiveFrom k g ws 1#32 (clearStamps ws) := by
  intro i hi hg
  rw [wGen_clearStamps ws (by rw [hlen]; unfold kslot aWords kWords kSlots at *; omega)] at hg
  exact absurd hg (by decide)

/-- **An enclosing walk's memo invariant survives the call**, for a predicate that only gets weaker (a larger
store). -/
theorem MemoOK.liveFrom {P P' : BitVec 64 → BitVec 32 → Prop} {k : Nat} {gen gen' : BitVec 32}
    {ws ws' : List (BitVec 64)} (hm : MemoOK P k gen ws) (hl : LiveFrom k gen ws gen' ws')
    (hPP : ∀ key res, P key res → P' key res) : MemoOK P' k gen' ws' := by
  intro i hi hg
  obtain ⟨h1, h2, h3⟩ := hl i hi hg
  rw [h2, h3]
  exact hPP _ _ (hm i hi h1)

end ConLecheX86.Prove.Walk
