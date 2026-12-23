import ConLecheX86.Prove.Env.View
import ConLecheX86.Prove.Env.GateKeep
import ConLecheX86.Prove.Env.Halves
import X86WP.Tactic

open Kraken.X64

set_option linter.unusedVariables false

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Env
open ConLecheX86.Prove.Store (fld StoreImg)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.Prove.Cap16.EnvFrame

/-! ## The halves of a word list, replaced in a run -/

def setHalves (ws : List (BitVec 64)) (j : Nat) (vs : List (BitVec 32)) : List (BitVec 64) :=
  join32 ((halves ws).take j ++ vs ++ (halves ws).drop (j + vs.length))

theorem len_mid (ws : List (BitVec 64)) (j : Nat) (vs : List (BitVec 32))
    (hj : j + vs.length ≤ 2 * ws.length) :
    ((halves ws).take j ++ vs ++ (halves ws).drop (j + vs.length)).length = 2 * ws.length := by
  simp only [List.length_append, List.length_take, List.length_drop, length_halves]
  omega

theorem halves_setHalves (ws : List (BitVec 64)) (j : Nat) (vs : List (BitVec 32))
    (hj : j + vs.length ≤ 2 * ws.length) :
    halves (setHalves ws j vs) = (halves ws).take j ++ vs ++ (halves ws).drop (j + vs.length) := by
  unfold setHalves
  rw [halves_join _ (by rw [len_mid ws j vs hj]; omega)]

theorem length_setHalves (ws : List (BitVec 64)) (j : Nat) (vs : List (BitVec 32))
    (hj : j + vs.length ≤ 2 * ws.length) : (setHalves ws j vs).length = ws.length := by
  unfold setHalves
  rw [length_join32 _ (by rw [len_mid ws j vs hj]; omega), len_mid ws j vs hj]
  omega

/-- A word is its two halves (high ++ low), also past the end (both 0). -/
theorem getD_halves : ∀ (ws : List (BitVec 64)) (q : Nat),
    ws.getD q 0 = (halves ws).getD (2 * q + 1) 0 ++ (halves ws).getD (2 * q) 0
  | [], q => by simp [halves]
  | w :: ws, 0 => by
    simp only [halves, List.getD_cons_zero, List.getD_cons_succ, Nat.mul_zero, Nat.zero_add]
    apply BitVec.eq_of_toNat_eq
    rw [append_toNat, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
      Nat.shiftRight_eq_div_pow]
    have := w.isLt
    omega
  | w :: ws, q + 1 => by
    rw [show 2 * (q + 1) + 1 = (2 * q + 1) + 2 by omega, show 2 * (q + 1) = 2 * q + 2 by omega]
    simp only [halves, List.getD_cons_succ]
    exact getD_halves ws q

theorem halves_getD_out (ws : List (BitVec 64)) (j : Nat) (vs : List (BitVec 32))
    (hj : j + vs.length ≤ 2 * ws.length) (i : Nat) (hi : i < j ∨ j + vs.length ≤ i) :
    (halves (setHalves ws j vs)).getD i 0 = (halves ws).getD i 0 := by
  rw [halves_setHalves ws j vs hj]
  have hl := length_halves ws
  have ht : ((halves ws).take j).length = j := by rw [List.length_take]; omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rcases hi with hi | hi
  · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt hi]
  · rw [List.getElem?_append_right (by simp only [List.length_append]; omega), List.getElem?_drop]
    simp only [List.length_append, ht]
    congr 2
    omega

theorem halves_getD_in (ws : List (BitVec 64)) (j : Nat) (vs : List (BitVec 32))
    (hj : j + vs.length ≤ 2 * ws.length) (m : Nat) (hm : m < vs.length) :
    (halves (setHalves ws j vs)).getD (j + m) 0 = vs.getD m 0 := by
  rw [halves_setHalves ws j vs hj]
  have hl := length_halves ws
  have ht : ((halves ws).take j).length = j := by rw [List.length_take]; omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.append_assoc,
    List.getElem?_append_right (by omega), ht, Nat.add_sub_cancel_left, List.getElem?_append_left hm]

theorem getD_setHalves_out (ws : List (BitVec 64)) (j : Nat) (vs : List (BitVec 32))
    (hj : j + vs.length ≤ 2 * ws.length) (q : Nat) (hq : 2 * q + 1 < j ∨ j + vs.length ≤ 2 * q) :
    (setHalves ws j vs).getD q 0 = ws.getD q 0 := by
  rw [getD_halves (setHalves ws j vs) q, getD_halves ws q,
    halves_getD_out ws j vs hj (2 * q + 1) (by omega), halves_getD_out ws j vs hj (2 * q) (by omega)]

/-- Word agreement on `[lo, hi)`. -/
def WAgree (ws ws' : List (BitVec 64)) (lo hi : Nat) : Prop := ∀ q, lo ≤ q → q < hi → ws'.getD q 0 = ws.getD q 0

/-! ## The cells -/

theorem words32_heap_store (a : BitVec 64) (vs : List (BitVec 32)) :
    X86WP.Heap.pointsToWords32 a vs = ConLecheX86.Prove.Store.pointsToWords32 a vs := by
  induction vs generalizing a with
  | nil => rfl
  | cons v vs ih => rw [X86WP.Heap.pointsToWords32_cons, ConLecheX86.Prove.Store.pointsToWords32_cons, ih]

/-- `EnvCells` without ENV's words. -/
def EnvRest (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws)

theorem envCells_split (S : BitVec 64) (e : EnvImg) : EnvCells S e = ((e.eb ↦₆₄* e.ews) ∗ EnvRest S e) :=
  SepProp.Entails.antisymm (by unfold EnvCells EnvRest; xent) (by unfold EnvCells EnvRest; xent)

/-- The image with the halves `[j, j + |vs|)` of ENV replaced. -/
def _root_.ConLecheX86.Prove.Env.EnvImg.setHalves (e : EnvImg) (j : Nat) (vs : List (BitVec 32)) : EnvImg :=
  { e with ews := EnvFrame.setHalves e.ews j vs }

/-- **The hole** a run of `n` halves from `j` leaves in `EnvCells`. -/
def EnvHole (S : BitVec 64) (e : EnvImg) (j n : Nat) : SepProp :=
  EnvRest S e ∗ (ConLecheX86.Prove.Store.pointsToWords32 e.eb ((halves e.ews).take j) ∗
    ConLecheX86.Prove.Store.pointsToWords32 (e.eb + BitVec.ofNat 64 (4 * (j + n))) ((halves e.ews).drop (j + n)))

theorem addr4_add (a : BitVec 64) (j n : Nat) :
    a + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 (4 * n) = a + BitVec.ofNat 64 (4 * (j + n)) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.mul_add]

theorem words32_three (a : BitVec 64) (l : List (BitVec 32)) (j n : Nat) (hjn : j + n ≤ l.length) :
    (a ↦₃₂* l) = ((a + BitVec.ofNat 64 (4 * j)) ↦₃₂* l.extract j (j + n)) ∗
      ((a ↦₃₂* l.take j) ∗ ((a + BitVec.ofNat 64 (4 * (j + n))) ↦₃₂* l.drop (j + n))) := by
  have e1 : l = l.take j ++ (l.extract j (j + n) ++ l.drop (j + n)) := by
    rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left]
    conv => lhs; rw [← List.take_append_drop j l]
    congr 1
    conv => lhs; rw [← List.take_append_drop n (l.drop j)]
    rw [List.drop_drop]
  have hlt : (l.take j).length = j := by rw [List.length_take]; omega
  have hlm : (l.extract j (j + n)).length = n := by
    rw [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
  conv => lhs; rw [e1]
  rw [WordList.words32_append, WordList.words32_append, hlt, hlm, addr4_add, sepConj_left_comm]

/-- **Carve a run of `n` halves out of `EnvCells`.** -/
theorem env_carve (S : BitVec 64) (e : EnvImg) (j n : Nat) (hjn : j + n ≤ 2 * e.ews.length) :
    EnvCells S e = (ConLecheX86.Prove.Store.pointsToWords32 (e.eb + BitVec.ofNat 64 (4 * j))
      ((halves e.ews).extract j (j + n)) ∗ EnvHole S e j n) := by
  rw [envCells_split, words_halves, words32_three _ _ j n (by rw [length_halves]; exact hjn),
    words32_heap_store, words32_heap_store, words32_heap_store]
  unfold EnvHole
  apply SepProp.Entails.antisymm <;> xent

theorem envRest_setHalves (S : BitVec 64) (e : EnvImg) (j : Nat) (vs : List (BitVec 32))
    (hj : j + vs.length ≤ 2 * e.ews.length) : EnvRest S (e.setHalves j vs) = EnvRest S e := by
  unfold EnvRest EnvImg.setHalves
  rw [length_setHalves e.ews j vs hj]

theorem envHole_setHalves (S : BitVec 64) (e : EnvImg) (j : Nat) (vs : List (BitVec 32))
    (hj : j + vs.length ≤ 2 * e.ews.length) :
    EnvHole S (e.setHalves j vs) j vs.length = EnvHole S e j vs.length := by
  have hr := envRest_setHalves S e j vs hj
  unfold EnvHole
  rw [hr]
  have hh : halves (e.setHalves j vs).ews = (halves e.ews).take j ++ vs ++ (halves e.ews).drop (j + vs.length) :=
    halves_setHalves e.ews j vs hj
  have hl := length_halves e.ews
  have ht : ((halves e.ews).take j).length = j := by rw [List.length_take]; omega
  have e1 : (halves (e.setHalves j vs).ews).take j = (halves e.ews).take j := by
    rw [hh, List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have e2 : (halves (e.setHalves j vs).ews).drop (j + vs.length) = (halves e.ews).drop (j + vs.length) := by
    rw [hh, List.drop_append_of_le_length (by simp only [List.length_append, ht]; omega),
      List.drop_eq_nil_of_le (by simp only [List.length_append, ht]; omega), List.nil_append]
  have eb : (e.setHalves j vs).eb = e.eb := rfl
  rw [e1, e2, eb]

/-- **Put a run of `n` new halves back**: the hole and the new cells are `EnvCells` of the updated image. -/
theorem env_fill (S : BitVec 64) (e : EnvImg) (j : Nat) (vs : List (BitVec 32))
    (hj : j + vs.length ≤ 2 * e.ews.length) :
    (EnvHole S e j vs.length ∗ ConLecheX86.Prove.Store.pointsToWords32 (e.eb + BitVec.ofNat 64 (4 * j)) vs) =
      EnvCells S (e.setHalves j vs) := by
  have hj' : j + vs.length ≤ 2 * (e.setHalves j vs).ews.length := by
    show j + vs.length ≤ 2 * (EnvFrame.setHalves e.ews j vs).length
    rw [length_setHalves e.ews j vs hj]; exact hj
  rw [env_carve S (e.setHalves j vs) j vs.length hj', envHole_setHalves S e j vs hj]
  have hmid : (halves (e.setHalves j vs).ews).extract j (j + vs.length) = vs := by
    show (halves (EnvFrame.setHalves e.ews j vs)).extract j (j + vs.length) = vs
    rw [halves_setHalves e.ews j vs hj, List.extract_eq_take_drop]
    have hl := length_halves e.ews
    have ht : ((halves e.ews).take j).length = j := by rw [List.length_take]; omega
    rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
      List.nil_append, Nat.add_sub_cancel_left, List.take_append_of_le_length (Nat.le_refl _),
      List.take_of_length_le (Nat.le_refl _)]
  rw [hmid]
  exact sepConj_comm _ _

/-- The single half: `↦₃₂*` of one cell. -/
theorem words32_one (a : BitVec 64) (v : BitVec 32) : ConLecheX86.Prove.Store.pointsToWords32 a [v] = (a ↦₃₂ v) := by
  rw [ConLecheX86.Prove.Store.pointsToWords32_cons, ConLecheX86.Prove.Store.pointsToWords32_nil, sepConj_emp]

/-- **Carve ONE half** (`cap_promote_field`'s cell). -/
theorem env_carve1 (S : BitVec 64) (e : EnvImg) (j : Nat) (hj : j < 2 * e.ews.length) :
    EnvCells S e = (((e.eb + BitVec.ofNat 64 (4 * j)) ↦₃₂ (halves e.ews).getD j 0) ∗ EnvHole S e j 1) := by
  rw [env_carve S e j 1 (by omega)]
  have hl := length_halves e.ews
  have hx : (halves e.ews).extract j (j + 1) = [(halves e.ews).getD j 0] := by
    rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left, List.drop_eq_getElem_cons (by omega),
      List.take_succ_cons, List.take_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      Option.getD_some]
  rw [hx, words32_one]

/-- **Put ONE half back.** -/
theorem env_fill1 (S : BitVec 64) (e : EnvImg) (j : Nat) (v : BitVec 32) (hj : j < 2 * e.ews.length) :
    (EnvHole S e j 1 ∗ ((e.eb + BitVec.ofNat 64 (4 * j)) ↦₃₂ v)) = EnvCells S (e.setHalves j [v]) := by
  rw [← env_fill S e j [v] (by simp only [List.length_cons, List.length_nil]; omega), words32_one]
  rfl

/-! ## The frames of the CREC decode -/

theorem u32At_frame {ws ws' : List (BitVec 64)} {p k m : Nat} (h : WAgree ws ws' p (p + k)) (hm : m / 2 < k) :
    u32At ws' p m = u32At ws p m := by
  unfold u32At; rw [h (p + m / 2) (by omega) (by omega)]

theorem ListAt.frame {ws ws' : List (BitVec 64)} {lim p : Nat} {hs : List Nat}
    (hl : ListAt ws lim p hs) (h : WAgree ws ws' p (p + listWords hs.length)) : ListAt ws' lim p hs := by
  obtain ⟨h1, h2, h3⟩ := hl
  refine ⟨h1, ?_, fun i hi => ?_⟩
  · rw [u32At_frame h (by unfold listWords; omega)]; exact h2
  · rw [u32At_frame h (by unfold listWords; omega)]; exact h3 i hi

/-- The words a fire record occupies. -/
def fireWords : RecRuleFireH → Nat
  | .plain => 0
  | .levels lv => 1 + (lv.length + 1) / 2
  | .nested lv ps => 1 + (lv.length + 1) / 2 + listWords ps.length

theorem FireAt.frame {ws ws' : List (BitVec 64)} {lim f : Nat} {fr : RecRuleFireH}
    (hf : FireAt ws lim f fr) (h : WAgree ws ws' f (f + fireWords fr)) : FireAt ws' lim f fr := by
  cases fr with
  | plain => exact hf
  | levels lv =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := hf
    have hw : ws'.getD f 0 = ws.getD f 0 := h f (Nat.le_refl _) (by simp only [fireWords]; omega)
    have hr : WAgree ws ws' (f + 1) (f + 1 + (lv.length + 1) / 2) :=
      fun q h1 h2 => h q (by omega) (by simp only [fireWords]; omega)
    refine ⟨h0, h1, by rw [hw]; exact h2, by rw [hw]; exact h3, fun i hi => ?_⟩
    rw [u32At_frame hr (by omega)]; exact h4 i hi
  | nested lv ps =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hf
    have hw : ws'.getD f 0 = ws.getD f 0 := h f (Nat.le_refl _) (by simp only [fireWords]; unfold listWords; omega)
    have hr : WAgree ws ws' (f + 1) (f + 1 + (lv.length + 1) / 2) :=
      fun q h1 h2 => h q (by omega) (by simp only [fireWords]; unfold listWords; omega)
    refine ⟨h0, h1, by rw [hw]; exact h2, by rw [hw]; exact h3, fun i hi => ?_, ?_⟩
    · rw [u32At_frame hr (by omega)]; exact h4 i hi
    · exact ListAt.frame h5 (fun q h1 h2 => h q (by omega) (by simp only [fireWords]; omega))

theorem RuleAt.frame {ws ws' : List (BitVec 64)} {lim r : Nat} {rl : RecRuleH}
    (hr : RuleAt ws lim r rl) (h : WAgree ws ws' r (r + 2))
    (hf : WAgree ws ws' (fld (ws.getD (r + 1) 0) 32 32) (fld (ws.getD (r + 1) 0) 32 32 + fireWords rl.fire)) :
    RuleAt ws' lim r rl := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  have w0 : ws'.getD r 0 = ws.getD r 0 := h r (Nat.le_refl _) (by omega)
  have w1 : ws'.getD (r + 1) 0 = ws.getD (r + 1) 0 := h (r + 1) (by omega) (by omega)
  refine ⟨h1, by rw [w0]; exact h2, by rw [w0]; exact h3, by rw [w1]; exact h4, ?_⟩
  rw [w1]; exact FireAt.frame h5 hf

/-! ## The tails of a record lie in its tile -/

def InTile (ws : List (BitVec 64)) (o p n : Nat) : Prop :=
  n = 0 ∨ (p = 0 ∧ n ≤ 1) ∨ (o + 6 ≤ p ∧ p + n ≤ o + crecSize ws o)

def rulesExtent (ews : List (BitVec 64)) (o : Nat) : Nat × Nat :=
  (fld (ews.getD (o + 4) 0) 32 32, 2 * fld (ews.getD (o + 4) 0) 0 32)

/-- The word of the fire record the text writes BY POSITION: just past the rules. -/
def fireBase (ews : List (BitVec 64)) (o : Nat) : Nat := (rulesExtent ews o).1 + (rulesExtent ews o).2

/-- Its level count (bits 32..63 of its first word). -/
def fireLv (ews : List (BitVec 64)) (o : Nat) : Nat := fld (ews.getD (fireBase ews o) 0) 32 32

/-- The word of its pin list: after the kind word and the levels, two per word. -/
def firePin (ews : List (BitVec 64)) (o : Nat) : Nat := fireBase ews o + 1 + (fireLv ews o + 1) / 2

/-- Its kind byte (bits 0..7 of its first word): 1 `.nested`, 2 `.levels`; the text walks no other
(`cap_promote_fire`'s `movzbl (%rdi)`, then `cmpl $1` / `cmpl $2`). -/
def fireKind (ews : List (BitVec 64)) (o : Nat) : Nat := fld (ews.getD (fireBase ews o) 0) 0 8

def fireExtent (ews : List (BitVec 64)) (o : Nat) : Nat × Nat :=
  (fireBase ews o,
    if fireKind ews o = 1 then firePin ews o + (u32At ews (firePin ews o) 0 + 2) / 2 - fireBase ews o
    else if fireKind ews o = 2 then 1 + (fireLv ews o + 1) / 2
    else 1)

theorem fireExtent_one {ews : List (BitVec 64)} {o : Nat} (h : fireKind ews o = 1) :
    (fireExtent ews o).2 = firePin ews o + (u32At ews (firePin ews o) 0 + 2) / 2 - fireBase ews o := by
  show (if fireKind ews o = 1 then _ else _) = _
  rw [if_pos h]

theorem fireExtent_two {ews : List (BitVec 64)} {o : Nat} (h : fireKind ews o = 2) :
    (fireExtent ews o).2 = 1 + (fireLv ews o + 1) / 2 := by
  show (if fireKind ews o = 1 then _ else if fireKind ews o = 2 then _ else _) = _
  rw [if_neg (show fireKind ews o ≠ 1 by omega), if_pos h]

/-- The extent holds the kind word. -/
theorem fireExtent_pos (ews : List (BitVec 64)) (o : Nat) : 1 ≤ (fireExtent ews o).2 := by
  by_cases h1 : fireKind ews o = 1
  · rw [fireExtent_one h1]; simp only [firePin]; omega
  · by_cases h2 : fireKind ews o = 2
    · rw [fireExtent_two h2]; omega
    · show 1 ≤ (if fireKind ews o = 1 then _ else if fireKind ews o = 2 then _ else _)
      rw [if_neg h1, if_neg h2]; exact Nat.le_refl 1

/-- At kind 1 or 2 the extent holds the levels: the pin word is at most one past it. -/
theorem fireExtent_lv {ews : List (BitVec 64)} {o : Nat} (h : fireKind ews o = 1 ∨ fireKind ews o = 2) :
    firePin ews o ≤ fireBase ews o + (fireExtent ews o).2 := by
  rcases h with h | h
  · rw [fireExtent_one h]; simp only [firePin]; omega
  · rw [fireExtent_two h]; simp only [firePin]; omega

def FireWalked (ws : List (BitVec 64)) (o : Nat) : Prop :=
  fld (ws.getD (o + 4) 0) 32 32 ≠ 0 ∧ fireBase ws o < o + crecSize ws o

instance (ws : List (BitVec 64)) (o : Nat) : Decidable (FireWalked ws o) := by
  unfold FireWalked; exact inferInstance

def KTails (ws : List (BitVec 64)) (o : Nat) : CInfoH → Prop
  | .indInfo _ caps => InTile ws o (fld (ws.getD (o + 4) 0) 0 32) (listWords caps.all.length) ∧
      InTile ws o (fld (ws.getD (o + 4) 0) 32 32) (listWords caps.ctors.length) ∧
      (c5Of ws o ≠ 0 → InTile ws o (c5Of ws o) (tableWords (fld (ws.getD (c5Of ws o) 0) 32 32)))
  | .recInfo _ _ _ _ rules => InTile ws o (fld (ws.getD (o + 4) 0) 32 32) (2 * rules.length) ∧
      (∀ i (hi : i < rules.length),
        InTile ws o (fld (ws.getD (fld (ws.getD (o + 4) 0) 32 32 + 2 * i + 1) 0) 32 32) (fireWords rules[i].fire)) ∧
      (FireWalked ws o → InTile ws o (fireExtent ws o).1 (fireExtent ws o).2) ∧
      (fld (ws.getD (o + 4) 0) 32 32 ≠ 0 → fld (ws.getD (o + 4) 0) 32 32 ≤ o + crecSize ws o)
  | _ => True

structure TRun where
  p : Nat
  n : Nat
  w : Bool

/-- A list run: written when the list has an element (a list of count 0 is its count word, read and never
written). -/
def listRun (p len : Nat) : TRun := ⟨p, listWords len, decide (len ≠ 0)⟩

def tailRuns (ws : List (BitVec 64)) (o : Nat) : CInfoH → List TRun
  | .axiomInfo v => [listRun (fld (ws.getD (o + 1) 0) 32 32) v.lps.length]
  | .defnInfo v _ _ => [listRun (fld (ws.getD (o + 1) 0) 32 32) v.lps.length]
  | .thmInfo v => [listRun (fld (ws.getD (o + 1) 0) 32 32) v.lps.length]
  | .ctorInfo v _ _ _ => [listRun (fld (ws.getD (o + 1) 0) 32 32) v.lps.length]
  | .indInfo v caps => [listRun (fld (ws.getD (o + 1) 0) 32 32) v.lps.length,
      listRun (fld (ws.getD (o + 4) 0) 0 32) caps.all.length,
      listRun (fld (ws.getD (o + 4) 0) 32 32) caps.ctors.length,
      ⟨c5Of ws o, if c5Of ws o = 0 then 0 else tableWords (fld (ws.getD (c5Of ws o) 0) 32 32), true⟩]
  | .recInfo v _ _ _ rules => [listRun (fld (ws.getD (o + 1) 0) 32 32) v.lps.length,
      ⟨fld (ws.getD (o + 4) 0) 32 32, 2 * rules.length, decide (rules.length ≠ 0)⟩,
      if FireWalked ws o then ⟨(fireExtent ws o).1, (fireExtent ws o).2, true⟩ else ⟨0, 0, false⟩]

/-- **Two runs share no word where one of them is written**. Excepted, as
`InTile` excepts them: an empty run, a run at word 0 (a list at offset 0 is the empty one, `env_word0`, and
nothing writes there), and a pair of runs neither of which `cap_promote` writes into. -/
def RunsApart (a b : TRun) : Prop :=
  (a.w = false ∧ b.w = false) ∨ a.n = 0 ∨ b.n = 0 ∨ a.p = 0 ∨ b.p = 0 ∨ a.p + a.n ≤ b.p ∨ b.p + b.n ≤ a.p

def TailsApart (ws : List (BitVec 64)) (o : Nat) (c : CInfoH) : Prop :=
  (tailRuns ws o c).Pairwise RunsApart

def TailsIn (ws : List (BitVec 64)) (o : Nat) (c : CInfoH) : Prop :=
  6 ≤ crecSize ws o ∧ InTile ws o (fld (ws.getD (o + 1) 0) 32 32) (listWords c.cv.lps.length) ∧ KTails ws o c ∧
    TailsApart ws o c

def TileAgree (ws ws' : List (BitVec 64)) (o : Nat) : Prop :=
  WAgree ws ws' o (o + crecSize ws o) ∧ WAgree ws ws' 0 1

theorem InTile.agree {ws ws' : List (BitVec 64)} {o p n : Nat} (ht : InTile ws o p n) (ha : TileAgree ws ws' o) :
    WAgree ws ws' p (p + n) := by
  intro q h1 h2
  rcases ht with h | ⟨hp, hn⟩ | ⟨hp, hn⟩
  · omega
  · exact ha.2 q (by omega) (by omega)
  · exact ha.1 q (by omega) (by omega)

theorem TileAgree.hdr {ws ws' : List (BitVec 64)} {o : Nat} (ha : TileAgree ws ws' o) (h6 : 6 ≤ crecSize ws o)
    (d : Nat) (hd : d < 6) : ws'.getD (o + d) 0 = ws.getD (o + d) 0 :=
  ha.1 (o + d) (by omega) (by omega)

theorem KindAt.frame {ws ws' : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hk : KindAt ws lim o c)
    (ht : TailsIn ws o c) (ha : TileAgree ws ws' o) : KindAt ws' lim o c := by
  have h6 := ht.1
  have w0 := ha.hdr h6 0 (by omega)
  have w2 := ha.hdr h6 2 (by omega)
  have w3 := ha.hdr h6 3 (by omega)
  have w4 := ha.hdr h6 4 (by omega)
  simp only [Nat.add_zero] at w0
  have kt := ht.2.2.1
  cases c with
  | axiomInfo v => simp only [KindAt] at hk ⊢; rw [w0]; exact hk
  | defnInfo v x hint =>
    simp only [KindAt] at hk ⊢
    obtain ⟨h1, h2, h3⟩ := hk
    refine ⟨by rw [w0]; exact h1, by rw [w2]; exact h2, ?_⟩
    rw [w0, w3]; exact h3
  | thmInfo v => simp only [KindAt] at hk ⊢; rw [w0]; exact hk
  | indInfo v caps =>
    simp only [KindAt] at hk ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6', h7, h8⟩ := hk
    simp only [KTails] at kt
    rw [w0, w3, w4]
    exact ⟨h1, h2, h3, h4, h5, h6', ListAt.frame h7 (kt.1.agree ha), ListAt.frame h8 (kt.2.1.agree ha)⟩
  | ctorInfo v nP nF T =>
    simp only [KindAt] at hk ⊢
    rw [w0, w2, w3]; exact hk
  | recInfo v mI rP isK rules =>
    simp only [KindAt] at hk ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6'⟩ := hk
    simp only [KTails] at kt
    rw [w0, w3, w4]
    refine ⟨h1, h2, h3, h4, h5, fun i hi => ?_⟩
    have hrun := kt.1.agree ha
    have hrr : WAgree ws ws' (fld (ws.getD (o + 4) 0) 32 32 + 2 * i) (fld (ws.getD (o + 4) 0) 32 32 + 2 * i + 2) :=
      fun q q1 q2 => hrun q (by omega) (by omega)
    exact RuleAt.frame (h6' i hi) hrr (by
      have := (kt.2.1 i hi).agree ha
      exact this)

theorem CRecOK.frame {ws ws' : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (ht : TailsIn ws o c) (ha : TileAgree ws ws' o) : CRecOK ws' lim o c := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hc
  have h6 := ht.1
  have w1 := ha.hdr h6 1 (by omega)
  have w2 := ha.hdr h6 2 (by omega)
  refine ⟨h0, by rw [w1]; exact h1, ?_, by rw [w2]; exact h3, KindAt.frame h4 ht ha⟩
  rw [w1]; exact ListAt.frame h2 (ht.2.1.agree ha)

theorem crecSize_frame {ws ws' : List (BitVec 64)} {o : Nat} (ha : TileAgree ws ws' o) (h6 : 6 ≤ crecSize ws o) :
    crecSize ws' o = crecSize ws o := by
  unfold crecSize; have := ha.hdr h6 0 (by omega); simp only [Nat.add_zero] at this; rw [this]

theorem fire_parts_of {ws ws' : List (BitVec 64)} {o : Nat} (hb : fireBase ws' o = fireBase ws o)
    (key : ∀ q, (fireExtent ws o).1 ≤ q → q < (fireExtent ws o).1 + (fireExtent ws o).2 →
      ws'.getD q 0 = ws.getD q 0) :
    fireLv ws' o = fireLv ws o ∧ firePin ws' o = firePin ws o ∧ fireKind ws' o = fireKind ws o ∧
      (fireKind ws o = 1 → u32At ws' (firePin ws o) 0 = u32At ws (firePin ws o) 0) := by
  have he1 : (fireExtent ws o).1 = fireBase ws o := rfl
  have hpos := fireExtent_pos ws o
  have h0 : ws'.getD (fireBase ws o) 0 = ws.getD (fireBase ws o) 0 := key (fireBase ws o) (by omega) (by omega)
  have hl : fireLv ws' o = fireLv ws o := by unfold fireLv; rw [hb, h0]
  have hp : firePin ws' o = firePin ws o := by unfold firePin; rw [hb, hl]
  have hk : fireKind ws' o = fireKind ws o := by unfold fireKind; rw [hb, h0]
  refine ⟨hl, hp, hk, fun h1 => ?_⟩
  have hext := fireExtent_one h1
  have hpq : fireBase ws o < firePin ws o := by simp only [firePin]; omega
  unfold u32At
  simp only [Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero]
  rw [key (firePin ws o) (by omega) (by omega)]

theorem fireExtent_of {ws ws' : List (BitVec 64)} {o : Nat} (hb : fireBase ws' o = fireBase ws o)
    (key : ∀ q, (fireExtent ws o).1 ≤ q → q < (fireExtent ws o).1 + (fireExtent ws o).2 →
      ws'.getD q 0 = ws.getD q 0) :
    fireExtent ws' o = fireExtent ws o := by
  obtain ⟨hl, hp, hk, hu⟩ := fire_parts_of hb key
  unfold fireExtent
  rw [hb, hk, hp, hl]
  by_cases h1 : fireKind ws o = 1
  · rw [if_pos h1, if_pos h1, hu h1]
  · rw [if_neg h1, if_neg h1]

/-- The words of the by-position fire record are the tile's when its extent lies in the tile. -/
theorem fire_words {ws ws' : List (BitVec 64)} {o : Nat} (ha : TileAgree ws ws' o)
    (hin : InTile ws o (fireExtent ws o).1 (fireExtent ws o).2) :
    ∀ q, (fireExtent ws o).1 ≤ q → q < (fireExtent ws o).1 + (fireExtent ws o).2 →
      ws'.getD q 0 = ws.getD q 0 := by
  intro q h1 h2
  rcases hin with h | ⟨hp, hn⟩ | ⟨hp, hn⟩
  · omega
  · exact ha.2 q (by omega) (by omega)
  · exact ha.1 q (by omega) (by omega)

theorem fireBase_frame {ws ws' : List (BitVec 64)} {o : Nat} (ha : TileAgree ws ws' o)
    (h6 : 6 ≤ crecSize ws o) : fireBase ws' o = fireBase ws o := by
  have w4 := ha.hdr h6 4 (by omega)
  simp only [fireBase, rulesExtent, w4]

theorem fire_parts_frame {ws ws' : List (BitVec 64)} {o : Nat} (ha : TileAgree ws ws' o)
    (h6 : 6 ≤ crecSize ws o) (hin : InTile ws o (fireExtent ws o).1 (fireExtent ws o).2) :
    fireLv ws' o = fireLv ws o ∧ firePin ws' o = firePin ws o ∧ fireKind ws' o = fireKind ws o ∧
      (fireKind ws o = 1 → u32At ws' (firePin ws o) 0 = u32At ws (firePin ws o) 0) :=
  fire_parts_of (fireBase_frame ha h6) (fire_words ha hin)

theorem fireExtent_frame {ws ws' : List (BitVec 64)} {o : Nat} (ha : TileAgree ws ws' o)
    (h6 : 6 ≤ crecSize ws o) (hin : InTile ws o (fireExtent ws o).1 (fireExtent ws o).2) :
    fireExtent ws' o = fireExtent ws o :=
  fireExtent_of (fireBase_frame ha h6) (fire_words ha hin)

/-- **Whether the text walks the fire record is read in the header** (word 4 and the size word). -/
theorem fireWalked_frame {ws ws' : List (BitVec 64)} {o : Nat} (ha : TileAgree ws ws' o)
    (h6 : 6 ≤ crecSize ws o) : FireWalked ws' o ↔ FireWalked ws o := by
  have w4 := ha.hdr h6 4 (by omega)
  unfold FireWalked
  rw [w4, fireBase_frame ha h6, crecSize_frame ha h6]

/-- **The runs of a record are read in its tile**: their first words are header words or words inside the
tail before them, and their lengths are the view's or words in the tile. -/
theorem tailRuns_frame {ws ws' : List (BitVec 64)} {o : Nat} {c : CInfoH} (ht : TailsIn ws o c)
    (ha : TileAgree ws ws' o) : tailRuns ws' o c = tailRuns ws o c := by
  have h6 := ht.1
  have w1 := ha.hdr h6 1 (by omega)
  have w4 := ha.hdr h6 4 (by omega)
  have w5 := ha.hdr h6 5 (by omega)
  have hc5 : c5Of ws' o = c5Of ws o := by unfold c5Of; rw [w5]
  have kt := ht.2.2.1
  cases c with
  | indInfo v caps =>
    simp only [KTails] at kt
    have wt : (if c5Of ws o = 0 then 0 else tableWords (fld (ws'.getD (c5Of ws o) 0) 32 32)) =
        (if c5Of ws o = 0 then 0 else tableWords (fld (ws.getD (c5Of ws o) 0) 32 32)) := by
      by_cases h5 : c5Of ws o = 0
      · rw [if_pos h5, if_pos h5]
      · rw [if_neg h5, if_neg h5]
        rcases kt.2.2 h5 with h | ⟨hp, _⟩ | ⟨hp, hn⟩
        · unfold tableWords at h; omega
        · exact absurd hp h5
        · rw [ha.1 (c5Of ws o) (by omega) (by unfold tableWords at hn; omega)]
    unfold tailRuns
    rw [w1, w4, hc5, wt]
  | recInfo v mI rP isK rules =>
    simp only [KTails] at kt
    have hfw := fireWalked_frame ha h6
    have wf : (if FireWalked ws' o then (⟨(fireExtent ws' o).1, (fireExtent ws' o).2, true⟩ : TRun)
          else ⟨0, 0, false⟩) =
        (if FireWalked ws o then (⟨(fireExtent ws o).1, (fireExtent ws o).2, true⟩ : TRun)
          else ⟨0, 0, false⟩) := by
      by_cases hne : FireWalked ws o
      · rw [if_pos (hfw.mpr hne), if_pos hne, fireExtent_frame ha h6 (kt.2.2.1 hne)]
      · rw [if_neg (fun h => hne (hfw.mp h)), if_neg hne]
    unfold tailRuns
    rw [w1, w4, wf]
  | axiomInfo v => unfold tailRuns; rw [w1]
  | defnInfo v x hint => unfold tailRuns; rw [w1]
  | thmInfo v => unfold tailRuns; rw [w1]
  | ctorInfo v nP nF T => unfold tailRuns; rw [w1]

/-- The tails stay in the tile when the tile's words do not move. -/
theorem TailsIn.frame {ws ws' : List (BitVec 64)} {o : Nat} {c : CInfoH} (ht : TailsIn ws o c)
    (ha : TileAgree ws ws' o) : TailsIn ws' o c := by
  have h6 := ht.1
  have hs := crecSize_frame ha h6
  have w1 := ha.hdr h6 1 (by omega)
  have w4 := ha.hdr h6 4 (by omega)
  have w5 := ha.hdr h6 5 (by omega)
  have hc5 : c5Of ws' o = c5Of ws o := by unfold c5Of; rw [w5]
  have iT : ∀ p n, InTile ws o p n → InTile ws' o p n := fun p n h => by unfold InTile at h ⊢; rw [hs]; exact h
  refine ⟨by rw [hs]; exact h6, by rw [w1]; exact iT _ _ ht.2.1, ?_,
    by unfold TailsApart; rw [tailRuns_frame ht ha]; exact ht.2.2.2⟩
  have kt := ht.2.2.1
  cases c with
  | indInfo v caps =>
    simp only [KTails] at kt ⊢
    rw [w4, hc5]
    refine ⟨iT _ _ kt.1, iT _ _ kt.2.1, fun hne => ?_⟩
    have hin := kt.2.2 hne
    rcases hin with h | ⟨hp, _⟩ | ⟨hp, hn⟩
    · unfold tableWords at h; omega
    · exact absurd hp hne
    · have wc := ha.1 (c5Of ws o) (by omega) (by unfold tableWords at hn; omega)
      rw [wc]; exact iT _ _ (Or.inr (Or.inr ⟨hp, hn⟩))
  | recInfo v mI rP isK rules =>
    have hfw := fireWalked_frame ha h6
    simp only [KTails] at kt ⊢
    rw [w4, hfw]
    refine ⟨iT _ _ kt.1, fun i hi => ?_, fun hne => ?_, fun hp => ?_⟩
    · have hrun := kt.1.agree ha
      have wr := hrun (fld (ws.getD (o + 4) 0) 32 32 + 2 * i + 1) (by omega) (by omega)
      rw [wr]; exact iT _ _ (kt.2.1 i hi)
    · rw [fireExtent_frame ha h6 (kt.2.2.1 hne)]
      exact iT _ _ (kt.2.2.1 hne)
    · rw [hs]; exact kt.2.2.2 hp
  | axiomInfo v => trivial
  | defnInfo v x hint => trivial
  | thmInfo v => trivial
  | ctorInfo v nP nF T => trivial

theorem off_lt {off : List Nat} (hm : off.Pairwise (· < ·)) {i j a b : Nat} (hij : i < j)
    (ha : off[i]? = some a) (hb : off[j]? = some b) : a < b := by
  rw [List.pairwise_iff_getElem] at hm
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  exact hm i j hi hj hij

theorem tableAt_frame {ws ws' : List (BitVec 64)} {p : Nat} {c : CInfoH}
    (h : WAgree ws ws' p (p + tableWords (fld (ws.getD p 0) 32 32))) : tableAt ws' p c = tableAt ws p c := by
  have w0 : ws'.getD p 0 = ws.getD p 0 := h p (Nat.le_refl _) (by unfold tableWords; omega)
  have w1 : ws'.getD (p + 1) 0 = ws.getD (p + 1) 0 := h (p + 1) (by omega) (by unfold tableWords; omega)
  have hb : WAgree ws ws' (p + 2) (p + 2 + (fld (ws.getD p 0) 32 32 + 1) / 2) :=
    fun q q1 q2 => h q (by omega) (by unfold tableWords; omega)
  unfold tableAt
  rw [w0, w1]
  congr 1
  apply Array.ext (by simp) (fun i h1 h2 => ?_)
  simp only [Array.getElem_ofFn]
  rw [u32At_frame hb (by simp only [Array.size_ofFn] at h1; omega)]

/-- A record whose kind byte is 4 is an IND. -/
theorem ind_of_kind {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hk : KindAt ws lim o c)
    (h4 : kindOf ws o = 4) : ∃ v caps, c = .indInfo v caps := by
  unfold kindOf at h4
  cases c with
  | indInfo v caps => exact ⟨v, caps, rfl⟩
  | axiomInfo v => simp only [KindAt] at hk; omega
  | defnInfo v x hint => simp only [KindAt] at hk; omega
  | thmInfo v => simp only [KindAt] at hk; omega
  | ctorInfo v nP nF T => simp only [KindAt] at hk; omega
  | recInfo v mI rP isK rules => simp only [KindAt] at hk; omega

/-- The words an IND's table reads lie in its tile. -/
theorem table_agree {ws ws' : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (ht : TailsIn ws o c) (ha : TileAgree ws ws' o) (h4 : kindOf ws o = 4) (h5 : c5Of ws o ≠ 0) :
    WAgree ws ws' (c5Of ws o) (c5Of ws o + tableWords (fld (ws.getD (c5Of ws o) 0) 32 32)) := by
  obtain ⟨v, caps, rfl⟩ := ind_of_kind hc.2.2.2.2 h4
  have kt := ht.2.2.1
  simp only [KTails] at kt
  exact (kt.2.2 h5).agree ha

theorem kind_c5_frame {ws ws' : List (BitVec 64)} {o : Nat} (ha : TileAgree ws ws' o) (h6 : 6 ≤ crecSize ws o) :
    kindOf ws' o = kindOf ws o ∧ c5Of ws' o = c5Of ws o := by
  have w0 := ha.hdr h6 0 (by omega)
  have w5 := ha.hdr h6 5 (by omega)
  simp only [Nat.add_zero] at w0
  exact ⟨by unfold kindOf; rw [w0], by unfold c5Of; rw [w5]⟩

theorem mapAt_ews (e : EnvImg) (ws' : List (BitVec 64)) (j : Nat) : mapAt { e with ews := ws' } j = mapAt e j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [mapAt, ih]; rfl

end ConLecheX86.Prove.Cap16.EnvFrame
