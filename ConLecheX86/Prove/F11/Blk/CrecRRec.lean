import ConLecheX86.Prove.F11.Blk.CrecCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open X86WP.Loop
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.Store (pack fld)
open ConLecheX86.Prove.F11.G2
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecOK ListAt listWords crecSize c5Of kindOf tableAt
  tableWords AgreeBelow)
open ConLecheX86.Prove.Env.Halves (halves join32)
open ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11.Blk.CrecMakeCode

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace ConLecheX86.Prove.F11.Blk.CrecAny.RRec

/-! ## Lists -/

theorem getD_app_l {α : Type} (l1 l2 : List α) (i : Nat) (d : α) (h : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_r {α : Type} (l1 l2 : List α) (i : Nat) (d : α) (h : l1.length ≤ i) :
    (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem getD_take {α : Type} (l : List α) (n i : Nat) (d : α) (h : i < n) : (l.take n).getD i d = l.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos h]

theorem getD_drop {α : Type} (l : List α) (n i : Nat) (d : α) : (l.drop n).getD i d = l.getD (n + i) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- The halves of word `i` as `extractLsb'` (the form of a 64-bit store's halves). -/
theorem halves_getD2 (ws : List (BitVec 64)) (i : Nat) (hi : i < ws.length) :
    (halves ws).getD (2 * i) 0#32 = (ws.getD i 0#64).extractLsb' 0 32 ∧
      (halves ws).getD (2 * i + 1) 0#32 = (ws.getD i 0#64).extractLsb' 32 32 := by
  induction ws generalizing i with
  | nil => simp at hi
  | cons w ws ih =>
    cases i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i =>
      have := ih i (by simp only [List.length_cons] at hi; omega)
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega]
      simp only [ConLecheX86.Prove.Env.Halves.halves, List.getD_cons_succ]
      exact this

/-- A list of pairs, one per index. -/
theorem fm_len {α : Type} (n : Nat) (F : Nat → List α) (hF : ∀ i, (F i).length = 2) :
    ((List.range n).flatMap F).length = 2 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [hF]; omega

theorem fm_getD {α : Type} (n : Nat) (F : Nat → List α) (hF : ∀ i, (F i).length = 2) (i k : Nat) (hi : i < n)
    (hk : k < 2) (d : α) : ((List.range n).flatMap F).getD (2 * i + k) d = (F i).getD k d := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_or_ge i n with h | h
    · rw [getD_app_l _ _ _ _ (by rw [fm_len n F hF]; omega), ih h]
    · have hin : i = n := by omega
      subst hin
      rw [getD_app_r _ _ _ _ (by rw [fm_len i F hF]; omega), fm_len i F hF]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      congr 1; omega

/-! ## The cells of the tail -/

variable [XHost]

theorem frA_len (x : CmE) (ar : Bool) : (frA x ar).length = 2 * ((wsA x ar).length - (oA x ar + 6)) := by
  simp only [frA, ConLecheX86.Prove.Env.Halves.length_halves, List.length_drop]

theorem restA_len (x : CmE) (ar : Bool) (g : CmG) (b j : Nat) (h1 : b + j ≤ (outA x ar g).length)
    (h2 : (outA x ar g).length ≤ (frA x ar).length) : (restA x ar g b j).length = (frA x ar).length - b := by
  unfold restA
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

/-- A store of the next tail cell. -/
theorem restA_set (x : CmE) (ar : Bool) (g : CmG) (b j : Nat) (v : BitVec 32) (h1 : b + j < (outA x ar g).length)
    (h2 : (outA x ar g).length ≤ (frA x ar).length) (hv : (outA x ar g).getD (b + j) 0#32 = v) :
    (restA x ar g b j).set j v = restA x ar g b (j + 1) := by
  unfold restA
  rw [← List.drop_drop, ← List.drop_drop (i := j + 1), ← hv, ← getD_drop]
  exact ConLecheX86.Prove.Env.InstallCv.set_step _ _ _ _ (by simp only [List.length_drop]; omega)
    (by simp only [List.length_drop]; omega)

/-! ## REC's tail -/

theorem outA_rec (x : CmE) (ar : Bool) (g : CmG) (h6 : kindB x = 6) :
    outA x ar g = listOut g.lw ++ rulesOut g (nRul x) (fireOff x g (oA x ar)) ++
      (if hasFire x then fireOut g else []) := by
  simp only [outA, tailOut, oA]
  rw [if_neg (by omega), if_pos h6]

theorem rulesOut_len (g : CmG) (n f : Nat) : (rulesOut g n f).length = 4 * n := by
  unfold rulesOut
  rw [ConLecheX86.Prove.Env.Halves.length_halves, fm_len n _ (fun _ => rfl)]
  omega

theorem listOut_len (ws : List (BitVec 64)) (h : cntW ws + 1 ≤ 2 * ws.length) :
    (listOut ws).length = cntW ws + 1 + (if cntW ws % 2 = 0 then 1 else 0) := by
  unfold listOut
  split <;> simp only [List.length_append, List.length_take, ConLecheX86.Prove.Env.Halves.length_halves,
    List.length_cons, List.length_nil] <;> omega

theorem fireOut_len (g : CmG) (h1 : 2 + nLev g ≤ 2 * g.fw.length)
    (h2 : fireKind g = 1 → 2 + rnd2 (nLev g) + nPin g + 1 ≤ 2 * g.fw.length) :
    (fireOut g).length = 2 + rnd2 (nLev g) +
      (if fireKind g = 1 then nPin g + 1 + (if nPin g % 2 = 0 then 1 else 0) else 0) := by
  unfold fireOut
  simp only [rnd2] at *
  by_cases hk : fireKind g = 1
  · have := h2 hk
    rw [if_pos hk, if_pos hk]
    by_cases hl : nLev g % 2 = 1 <;> by_cases hp : nPin g % 2 = 0 <;>
      simp only [hl, hp, if_true, if_false, List.length_append, List.length_take, List.length_drop,
        ConLecheX86.Prove.Env.Halves.length_halves, List.length_cons, List.length_nil] <;> omega
  · rw [if_neg hk, if_neg hk]
    by_cases hl : nLev g % 2 = 1 <;>
      simp only [hl, if_true, if_false, List.length_append, List.length_take, List.length_drop,
        ConLecheX86.Prove.Env.Halves.length_halves, List.length_cons, List.length_nil] <;> omega

theorem outA_len_rec (x : CmE) (ar : Bool) (g : CmG) (h6 : kindB x = 6) (hl : cntW g.lw + 1 ≤ 2 * g.lw.length)
    (hfi : hasFire x = true → 2 + nLev g ≤ 2 * g.fw.length ∧
      (fireKind g = 1 → 2 + rnd2 (nLev g) + nPin g + 1 ≤ 2 * g.fw.length)) :
    (outA x ar g).length = 2 * (szA x ar g - 6) := by
  rw [outA_rec x ar g h6]
  simp only [szA, szOf, if_neg (show ¬ kindB x = 4 by omega), if_pos h6, List.length_append, listOut_len _ hl,
    rulesOut_len]
  cases hF : hasFire x
  · simp only [lw2, Bool.false_eq_true, if_false, List.length_nil]
    (repeat' split) <;> omega
  · obtain ⟨a1, a2⟩ := hfi hF
    simp only [if_true, fireOut_len g a1 a2, rnd2, lw2]
    (repeat' split) <;> omega

/-- The tail's cells fit the area's cells after the header. -/
theorem outA_le (x : CmE) (ar : Bool) (g : CmG) (hO : (outA x ar g).length = 2 * (szA x ar g - 6))
    (hfit : oA x ar + szA x ar g ≤ (wsA x ar).length) : (outA x ar g).length ≤ (frA x ar).length := by
  rw [hO, frA_len]; omega

theorem outA_nF (x : CmE) (ar : Bool) (g : CmG) (h6 : kindB x = 6) (hf : hasFire x = true) (i : Nat) :
    (outA x ar g).getD (nF x g + i) 0#32 = (fireOut g).getD i 0#32 := by
  rw [outA_rec x ar g h6, if_pos hf, getD_app_r _ _ _ _ (by simp only [List.length_append, rulesOut_len, nF, nL]; omega)]
  congr 1; simp only [List.length_append, rulesOut_len, nF, nL]; omega

theorem outA_len_fire (x : CmE) (ar : Bool) (g : CmG) (h6 : kindB x = 6) (hf : hasFire x = true) :
    (outA x ar g).length = nF x g + (fireOut g).length := by
  rw [outA_rec x ar g h6, if_pos hf]; simp only [List.length_append, rulesOut_len, nF, nL]

theorem outA_len_nofire (x : CmE) (ar : Bool) (g : CmG) (h6 : kindB x = 6) (hf : hasFire x = false) :
    (outA x ar g).length = nF x g := by
  rw [outA_rec x ar g h6]; simp only [hf, List.length_append, rulesOut_len, Bool.false_eq_true, if_false,
    List.length_nil, Nat.add_zero, nF, nL]

theorem halves1 (w : BitVec 64) : (halves [w]).length = 2 := rfl

theorem fire_w0 (g : CmG) : (fireOut g).getD 0 0#32 = (g.fw.getD 0 0#64).extractLsb' 0 32 ∧
    (fireOut g).getD 1 0#32 = (g.fw.getD 0 0#64).extractLsb' 32 32 := by
  unfold fireOut
  simp only [List.append_assoc]
  exact ⟨rfl, rfl⟩

theorem fire_lv (g : CmG) (i : Nat) (hi : i < nLev g) (h1 : 2 + nLev g ≤ 2 * g.fw.length) :
    (fireOut g).getD (2 + i) 0#32 = (halves g.fw).getD (2 + i) 0#32 := by
  unfold fireOut
  have hA : (((halves g.fw).drop 2).take (nLev g)).length = nLev g := by
    simp only [List.length_take, List.length_drop, ConLecheX86.Prove.Env.Halves.length_halves]; omega
  rw [getD_app_l _ _ _ _ (by simp only [List.length_append, halves1, hA]; split <;> simp <;> omega),
    getD_app_l _ _ _ _ (by simp only [List.length_append, halves1, hA]; omega),
    getD_app_r _ _ _ _ (by simp only [halves1]; omega), halves1, Nat.add_sub_cancel_left, getD_take _ _ _ _ hi,
    getD_drop]

theorem fire_lvpad (g : CmG) (ho : nLev g % 2 = 1) (h1 : 2 + nLev g ≤ 2 * g.fw.length) :
    (fireOut g).getD (2 + nLev g) 0#32 = 0#32 := by
  unfold fireOut
  have hA : (((halves g.fw).drop 2).take (nLev g)).length = nLev g := by
    simp only [List.length_take, List.length_drop, ConLecheX86.Prove.Env.Halves.length_halves]; omega
  have hB : (halves [g.fw.getD 0 0#64] ++ ((halves g.fw).drop 2).take (nLev g)).length = 2 + nLev g := by
    rw [List.length_append, halves1, hA]
  have hC : (halves [g.fw.getD 0 0#64] ++ ((halves g.fw).drop 2).take (nLev g) ++ [0#32]).length =
      2 + nLev g + 1 := by
    rw [List.length_append, hB]; rfl
  rw [if_pos ho, getD_app_l _ _ _ _ (by omega), getD_app_r _ _ _ _ (by omega), hB, Nat.sub_self]
  rfl

theorem fire_lvlen (g : CmG) (h1 : 2 + nLev g ≤ 2 * g.fw.length) :
    (halves [g.fw.getD 0 0#64] ++ ((halves g.fw).drop 2).take (nLev g) ++
      (if nLev g % 2 = 1 then [0#32] else [])).length = 2 + rnd2 (nLev g) := by
  have hA : (((halves g.fw).drop 2).take (nLev g)).length = nLev g := by
    simp only [List.length_take, List.length_drop, ConLecheX86.Prove.Env.Halves.length_halves]; omega
  simp only [List.length_append, halves1, hA, rnd2]
  split <;> simp <;> omega

theorem fire_pin (g : CmG) (hk : fireKind g = 1) (i : Nat) (hi : i ≤ nPin g)
    (h1 : 2 + nLev g ≤ 2 * g.fw.length) (h2 : 2 + rnd2 (nLev g) + nPin g + 1 ≤ 2 * g.fw.length) :
    (fireOut g).getD (2 + rnd2 (nLev g) + i) 0#32 = (halves g.fw).getD (2 + rnd2 (nLev g) + i) 0#32 := by
  have hL := fire_lvlen g h1
  unfold fireOut
  rw [if_pos hk, getD_app_r _ _ _ _ (by rw [hL]; omega), hL, Nat.add_sub_cancel_left,
    getD_app_l _ _ _ _ (by simp only [List.length_take, List.length_drop,
      ConLecheX86.Prove.Env.Halves.length_halves]; omega),
    getD_take _ _ _ _ (by omega), getD_drop]

theorem fire_pinpad (g : CmG) (hk : fireKind g = 1) (he : nPin g % 2 = 0)
    (h1 : 2 + nLev g ≤ 2 * g.fw.length) (h2 : 2 + rnd2 (nLev g) + nPin g + 1 ≤ 2 * g.fw.length) :
    (fireOut g).getD (2 + rnd2 (nLev g) + (nPin g + 1)) 0#32 = 0#32 := by
  have hL := fire_lvlen g h1
  have hP : (((halves g.fw).drop (2 + rnd2 (nLev g))).take (nPin g + 1)).length = nPin g + 1 := by
    simp only [List.length_take, List.length_drop, ConLecheX86.Prove.Env.Halves.length_halves]; omega
  unfold fireOut
  rw [if_pos hk, getD_app_r _ _ _ _ (by rw [hL]; omega), hL, Nat.add_sub_cancel_left, if_pos he,
    getD_app_r _ _ _ _ (by rw [hP]; exact Nat.le_refl _), hP, Nat.sub_self]
  rfl

/-! ## A 64-bit store into a list of 32-bit cells -/

theorem p32_eq (a : BitVec 64) (vs : List (BitVec 32)) :
    ConLecheX86.Prove.Store.pointsToWords32 a vs = X86WP.Heap.pointsToWords32 a vs := by
  induction vs generalizing a with
  | nil => rfl
  | cons v vs ih =>
    show (a ↦₃₂ v) ∗ ConLecheX86.Prove.Store.pointsToWords32 (a + 4#64) vs =
      (a ↦₃₂ v) ∗ X86WP.Heap.pointsToWords32 (a + 4#64) vs
    rw [ih]

theorem MemWr.w32s_64 {P F : SepProp} {a : BitVec 64} {vs : List (BitVec 32)} {j : Nat} {v : BitVec 64}
    (h : P ⊢ (a ↦₃₂* vs) ∗ F) (hoff : j + 1 < vs.length) :
    X86WP.MemWr (Satisfies P) (a + BitVec.ofNat 64 (4 * j)) .W64 v
      (Satisfies ((a ↦₃₂* ((vs.set j (v.extractLsb' 0 32)).set (j + 1) (v.extractLsb' 32 32))) ∗ F)) := by
  rw [← p32_eq] at h ⊢
  rw [ConLecheX86.Prove.Store.words32_two a vs j hoff, ← sepConj_assoc, ConLecheX86.Prove.Store.cells32_pair,
    sepConj_assoc] at h
  refine ConLecheX86.Prove.Store.MemWr.weaken (MemWr.of_pts64 (v := v) h) ?_
  intro m hm
  have hl : j + 1 < ((vs.set j (v.extractLsb' 0 32)).set (j + 1) (v.extractLsb' 32 32)).length := by
    simp only [List.length_set]; exact hoff
  rw [ConLecheX86.Prove.Store.words32_two a _ j hl]
  have e0 : ((vs.set j (v.extractLsb' 0 32)).set (j + 1) (v.extractLsb' 32 32)).getD j 0#32 = v.extractLsb' 0 32 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]; rfl
  have e1 : ((vs.set j (v.extractLsb' 0 32)).set (j + 1) (v.extractLsb' 32 32)).getD (j + 1) 0#32 =
      v.extractLsb' 32 32 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp only [List.length_set]; omega)]; rfl
  have e2 : ((vs.set j (v.extractLsb' 0 32)).set (j + 1) (v.extractLsb' 32 32)).take j = vs.take j := by
    rw [List.take_set_of_le (by omega), List.take_set_of_le (by omega)]
  have e3 : ((vs.set j (v.extractLsb' 0 32)).set (j + 1) (v.extractLsb' 32 32)).drop (j + 2) = vs.drop (j + 2) := by
    rw [List.drop_set_of_lt (by omega), List.drop_set_of_lt (by omega)]
  rw [e0, e1, e2, e3, ← sepConj_assoc, ← pointsTo64_halves, sepConj_assoc]
  exact hm

/-- `movq r, (%a,%idx,8)` into a list of 32-bit cells: cells `2 idx`, `2 idx + 1`. -/
theorem MemWr.w32s_ix0_64 {P F : SepProp} {a idx ea e : BitVec 64} {vs : List (BitVec 32)} {j : Nat}
    {v : BitVec 64} (hk : ea = e) (hf : Ix0Form e a idx 8) (hj : 2 * idx.toNat = j) (h : P ⊢ (a ↦₃₂* vs) ∗ F)
    (hb : j + 1 < vs.length) :
    X86WP.MemWr (Satisfies P) ea .W64 v
      (Satisfies ((a ↦₃₂* ((vs.set j (v.extractLsb' 0 32)).set (j + 1) (v.extractLsb' 32 32))) ∗ F)) := by
  subst hk; simp only [Ix0Form] at hf; subst hf
  rw [WordList.ix_addr0, show 8 * idx.toNat = 4 * j by omega]
  exact MemWr.w32s_64 h hb

/-- `movq r, c(%a,%idx,8)` into a list of 32-bit cells: cells `2 idx + c / 4`, `2 idx + c / 4 + 1`. -/
theorem MemWr.w32s_ix_64 {P F : SepProp} {a idx ea e : BitVec 64} {vs : List (BitVec 32)} {c j : Nat}
    {v : BitVec 64} (hk : ea = e) (hf : IxForm e a idx 8 c) (hj : 2 * idx.toNat + c / 4 = j) (hc : c % 8 = 0)
    (h : P ⊢ (a ↦₃₂* vs) ∗ F) (hb : j + 1 < vs.length) :
    X86WP.MemWr (Satisfies P) ea .W64 v
      (Satisfies ((a ↦₃₂* ((vs.set j (v.extractLsb' 0 32)).set (j + 1) (v.extractLsb' 32 32))) ∗ F)) := by
  subst hk; simp only [IxForm] at hf; subst hf
  rw [WordList.ix_addr, hc, show 8 * (idx.toNat + c / 8) = 4 * j by omega]
  have := MemWr.w32s_64 (v := v) h hb
  simpa using this

/-- `movq r, (%a)` into a list of 32-bit cells: cells 0, 1. -/
theorem MemWr.w32s_hd_64 {P F : SepProp} {a ea : BitVec 64} {vs : List (BitVec 32)} {v : BitVec 64}
    (hk : ea = a) (h : P ⊢ (a ↦₃₂* vs) ∗ F) (hb : 1 < vs.length) :
    X86WP.MemWr (Satisfies P) ea .W64 v
      (Satisfies ((a ↦₃₂* ((vs.set 0 (v.extractLsb' 0 32)).set 1 (v.extractLsb' 32 32))) ∗ F)) := by
  subst hk
  have := MemWr.w32s_64 (j := 0) (v := v) h hb
  simpa using this

theorem kind_eq {w : BitVec 64} (h : BitVec.setWidth 8 w = 1#8) : w.toNat % 256 = 1 := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth] at this
  exact this

theorem kind_ne {w : BitVec 64} (h : (BitVec.setWidth 8 w == 1#8) = false) : w.toNat % 256 ≠ 1 := by
  intro h1
  have : BitVec.setWidth 8 w = 1#8 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]; exact h1
  rw [this] at h; exact absurd h (by decide)

theorem fire_of_ne {x : CmE} (h : (dwW x 6 == 0#64) = false) : hasFire x = true := by
  unfold hasFire; rw [bne, h]; rfl

theorem nofire_of_eq {x : CmE} (h : dwW x 6 = 0#64) : hasFire x = false := by
  unfold hasFire; rw [h]; rfl

/-- The cells of the list at `r` written up to `j + k` are the cells to `b + j`, then the list at `r + 4 j` written
up to `k`. -/
theorem shift_mem (x : CmE) (ar : Bool) (g : CmG) (a r : BitVec 64) (b j k : Nat) (T : SepProp)
    (hr : r = a + BitVec.ofNat 64 (4 * b)) (h : b + j + k ≤ (outA x ar g).length) :
    ((a ↦₃₂* (outA x ar g).take b) ∗ ((r ↦₃₂* restA x ar g b (j + k)) ∗ T)) =
      ((a ↦₃₂* (outA x ar g).take (b + j)) ∗
        (((r + BitVec.ofNat 64 (4 * j)) ↦₃₂* restA x ar g (b + j) k) ∗ T)) := by
  have e1 : restA x ar g b (j + k) = ((outA x ar g).drop b).take j ++ restA x ar g (b + j) k := by
    unfold restA
    rw [List.take_add, List.drop_drop, List.append_assoc, Nat.add_assoc]
  have e2 : (outA x ar g).take (b + j) = (outA x ar g).take b ++ ((outA x ar g).drop b).take j := List.take_add
  have l1 : ((outA x ar g).take b).length = b := by simp only [List.length_take]; omega
  have l2 : (((outA x ar g).drop b).take j).length = j := by
    simp only [List.length_take, List.length_drop]; omega
  rw [e1, e2, WordList.words32_append r, WordList.words32_append a, l1, l2, hr]
  simp only [sepConj_assoc]

/-- The four cells of rule `i` in the rules output. -/
theorem rules_c (g : CmG) (n f i : Nat) (hi : i < n) :
    (rulesOut g n f).getD (4 * i) 0#32 = (g.rw.getD (2 * i) 0#64).extractLsb' 0 32 ∧
    (rulesOut g n f).getD (4 * i + 1) 0#32 = (g.rw.getD (2 * i) 0#64).extractLsb' 32 32 ∧
    (rulesOut g n f).getD (4 * i + 2) 0#32 = (pack ((g.rw.getD (2 * i + 1) 0#64).toNat % 2 ^ 32) f).extractLsb' 0 32 ∧
    (rulesOut g n f).getD (4 * i + 3) 0#32 =
      (pack ((g.rw.getD (2 * i + 1) 0#64).toNat % 2 ^ 32) f).extractLsb' 32 32 := by
  unfold rulesOut
  have hF : ∀ j, ([g.rw.getD (2 * j) 0#64, pack ((g.rw.getD (2 * j + 1) 0#64).toNat % 2 ^ 32) f]).length = 2 :=
    fun _ => rfl
  have hL := fm_len n _ hF
  have e0 := fm_getD n _ hF i 0 hi (by decide) 0#64
  have e1 := fm_getD n _ hF i 1 hi (by decide) 0#64
  rw [Nat.add_zero] at e0
  have a := halves_getD2 ((List.range n).flatMap fun j =>
    [g.rw.getD (2 * j) 0#64, pack ((g.rw.getD (2 * j + 1) 0#64).toNat % 2 ^ 32) f]) (2 * i) (by omega)
  have b := halves_getD2 ((List.range n).flatMap fun j =>
    [g.rw.getD (2 * j) 0#64, pack ((g.rw.getD (2 * j + 1) 0#64).toNat % 2 ^ 32) f]) (2 * i + 1) (by omega)
  rw [e0] at a
  rw [e1] at b
  rw [show 2 * (2 * i) = 4 * i by omega] at a
  rw [show 2 * (2 * i + 1) = 4 * i + 2 by omega, show 4 * i + 2 + 1 = 4 * i + 3 by omega] at b
  exact ⟨a.1, a.2, b.1, b.2⟩

/-- The rules part of the output, after the levels. -/
theorem outA_rul (x : CmE) (ar : Bool) (g : CmG) (h6 : kindB x = 6) (j : Nat) (hj : j < 4 * nRul x) :
    (outA x ar g).getD (nL g + j) 0#32 = (rulesOut g (nRul x) (fireOff x g (oA x ar))).getD j 0#32 := by
  rw [outA_rec x ar g h6, getD_app_l _ _ _ _ (by simp only [List.length_append, rulesOut_len, nL]; omega),
    getD_app_r _ _ _ _ (by simp only [nL]; omega)]
  simp only [nL, Nat.add_sub_cancel_left]

/-- The second word of a stored rule: the low half of the source word, the fire offset above. -/
theorem rule_w2 (w : BitVec 64) (f : Nat) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w) ||| BitVec.ofNat 64 f <<< 32) = pack (w.toNat % 2 ^ 32) f := by
  rw [ConLecheX86.Prove.Env.InstallCv.or_shl_pack' (a := BitVec.ofNat 64 f) (x := w.toNat % 2 ^ 32)
    (y := (BitVec.ofNat 64 f).toNat % 2 ^ 32) rfl (ConLecheX86.Prove.Env.InstallCv.zext32_toNat w)
    (Nat.mod_lt _ (by decide))]
  apply BitVec.eq_of_toNat_eq
  simp only [pack, BitVec.toNat_ofNat]
  omega

/-- The fire part starts inside the output. -/
theorem outA_nF_le (x : CmE) (ar : Bool) (g : CmG) (h6 : kindB x = 6) : nF x g ≤ (outA x ar g).length := by
  rw [outA_rec x ar g h6]; simp only [List.length_append, rulesOut_len, nF, nL]; omega

end ConLecheX86.Prove.F11.Blk.CrecAny.RRec

namespace ConLecheX86.Prove.F11.Blk.CrecAny

variable [XHost]

attribute [local xside] RRec.MemWr.w32s_ix0_64 RRec.MemWr.w32s_ix_64 RRec.MemWr.w32s_hd_64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The region of the cut `rules`. -/
theorem r_rules {k : Nat} (hk : XInfixAt code k) (x : CmE) (ar : Bool) (g : CmG) (Rf : SepProp) (ra : Int64)
    (t : MachineData) : (cuts x ar g Rf ra t).Region (Out x ar Rf ra t) .rules := by
  xenter hk
  obtain ⟨hb, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, h14, hk6, hn0, hr9, hcx, hr8, hdx2, hdx, hdi⟩ := hpre
  have hsrc := hfx.2.2.1
  have hrw := (hsrc.2.2.2.2.2 hk6).1 hn0
  have hO := RRec.outA_len_rec x ar g hk6 hsrc.2.2.2.1 (fun hF => ⟨((hsrc.2.2.2.2.2 hk6).2 hF).2.1,
    ((hsrc.2.2.2.2.2 hk6).2 hF).2.2⟩)
  have hOF := RRec.outA_le x ar g hO hfit
  have hnf := RRec.outA_nF_le x ar g hk6
  have hnf2 : nL g + 4 * nRul x ≤ (outA x ar g).length := hnf
  obtain ⟨i, hi⟩ : ∃ i, s.regs.rdx.toBitVec.toNat = 2 * i := ⟨s.regs.rdx.toBitVec.toNat / 2, by omega⟩
  have hin : i < nRul x := by omega
  have hlen := RRec.restA_len x ar g (nL g) (2 * s.regs.rdx.toBitVec.toNat) (by omega) hOF
  have hw9 : WrOK s.regs.r9.toBitVec (4 * ((frA x ar).length - nL g)) := by
    have := hwT.sub (4 * nL g) (4 * ((frA x ar).length - nL g)) (by omega)
    rwa [hax, ← hr9] at this
  have hb2 : nL g + 4 * nRul x ≤ (frA x ar).length := by omega
  have h1 : RdFrom x.src (s.regs.rcx.toBitVec + s.regs.rdx.toBitVec * 8#64) .W64
      (g.rw.getD s.regs.rdx.toBitVec.toNat 0#64) := by
    have := (hrw.1 s.regs.rdx.toBitVec.toNat (by omega)).1
    rwa [show s.regs.rcx.toBitVec + s.regs.rdx.toBitVec * 8#64 =
      dwW x 4 + BitVec.ofNat 64 (8 * s.regs.rdx.toBitVec.toNat) by
        rw [hcx]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        omega]
  have h1' := h1.2
  have h2 : RdFrom x.src (s.regs.rcx.toBitVec + s.regs.rdx.toBitVec * 8#64 + 8#64) .W32
      ((g.rw.getD (s.regs.rdx.toBitVec.toNat + 1) 0#64).setWidth 32) := by
    have := (hrw.1 (s.regs.rdx.toBitVec.toNat + 1) (by omega)).2.1
    rwa [show s.regs.rcx.toBitVec + s.regs.rdx.toBitVec * 8#64 + 8#64 =
      dwW x 4 + BitVec.ofNat 64 (8 * (s.regs.rdx.toBitVec.toNat + 1)) by
        rw [hcx]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        omega]
  have h2' := h2.2
  have hnr : nRul x < 2 ^ 32 := by unfold nRul; exact Nat.mod_lt _ (by decide)
  have hd2 : (s.regs.rdx.toBitVec + 2#64).toNat = s.regs.rdx.toBitVec.toNat + 2 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hc := RRec.rules_c g (nRul x) (fireOff x g (oA x ar)) i hin
  have hv0 : (outA x ar g).getD (nL g + 2 * s.regs.rdx.toBitVec.toNat) 0#32 =
      BitVec.extractLsb' 0 32 (g.rw.getD s.regs.rdx.toBitVec.toNat 0#64) := by
    rw [show 2 * s.regs.rdx.toBitVec.toNat = 4 * i by omega, RRec.outA_rul x ar g hk6 _ (by omega), hc.1, hi]
  have hv1 : (outA x ar g).getD (nL g + (2 * s.regs.rdx.toBitVec.toNat + 1)) 0#32 =
      BitVec.extractLsb' 32 32 (g.rw.getD s.regs.rdx.toBitVec.toNat 0#64) := by
    rw [show 2 * s.regs.rdx.toBitVec.toNat + 1 = 4 * i + 1 by omega, RRec.outA_rul x ar g hk6 _ (by omega), hc.2.1,
      hi]
  have hv2 : (outA x ar g).getD (nL g + (2 * s.regs.rdx.toBitVec.toNat + 2)) 0#32 =
      BitVec.extractLsb' 0 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (g.rw.getD (s.regs.rdx.toBitVec.toNat + 1) 0#64)) |||
        s.regs.rdi.toBitVec) := by
    rw [hdi, RRec.rule_w2, show 2 * s.regs.rdx.toBitVec.toNat + 2 = 4 * i + 2 by omega,
      RRec.outA_rul x ar g hk6 _ (by omega), hc.2.2.1, hi]
  have hv3 : (outA x ar g).getD (nL g + (2 * s.regs.rdx.toBitVec.toNat + 2 + 1)) 0#32 =
      BitVec.extractLsb' 32 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (g.rw.getD (s.regs.rdx.toBitVec.toNat + 1) 0#64)) |||
        s.regs.rdi.toBitVec) := by
    rw [hdi, RRec.rule_w2, show 2 * s.regs.rdx.toBitVec.toNat + 2 + 1 = 4 * i + 3 by omega,
      RRec.outA_rul x ar g hk6 _ (by omega), hc.2.2.2, hi]
  have hs0 := RRec.restA_set x ar g (nL g) (2 * s.regs.rdx.toBitVec.toNat) _ (by omega) hOF hv0
  have hs1 := RRec.restA_set x ar g (nL g) (2 * s.regs.rdx.toBitVec.toNat + 1) _ (by omega) hOF hv1
  have hs2 := RRec.restA_set x ar g (nL g) (2 * s.regs.rdx.toBitVec.toNat + 2) _ (by omega) hOF hv2
  have hs3 := RRec.restA_set x ar g (nL g) (2 * s.regs.rdx.toBitVec.toNat + 2 + 1) _ (by omega) hOF hv3
  rw [show 2 * s.regs.rdx.toBitVec.toNat + 1 + 1 = 2 * s.regs.rdx.toBitVec.toNat + 2 by omega] at hs1
  simp only [frameM, areaM] at hmem ⊢
  xrun hk
  ·
    have hne : s.regs.rdx.toBitVec.toNat + 2 ≠ 2 * nRul x := by
      intro h
      have e : s.regs.rdx.toBitVec + 2#64 = s.regs.r8.toBitVec := BitVec.eq_of_toNat_eq (by rw [hd2, hr8]; exact h)
      have h' := (show (s.regs.rdx.toBitVec + 2#64 == s.regs.r8.toBitVec) = false by assumption)
      rw [e] at h'; exact absurd h' (by simp)
    xcut .rules
    · exact ⟨hb, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, h14, hk6, hn0, hr9, hcx, hr8,
        by show (s.regs.rdx.toBitVec + 2#64).toNat % 2 = 0; omega,
        by show (s.regs.rdx.toBitVec + 2#64).toNat < 2 * nRul x; omega, hdi⟩
    · rw [hs0, hs1, hs2, hs3] at hm
      simp only [frameM, areaM]
      rw [hd2, show 2 * (s.regs.rdx.toBitVec.toNat + 2) = 2 * s.regs.rdx.toBitVec.toNat + 2 + 1 + 1 by omega]
      rw [BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
      xsep hm
    · simp only [mu, rank]
      omega
  ·
    have hl : s.regs.rdx.toBitVec.toNat + 2 = 2 * nRul x := by
      have := congrArg BitVec.toNat (show s.regs.rdx.toBitVec + 2#64 = s.regs.r8.toBitVec by assumption)
      rw [hd2, hr8] at this; exact this
    xcut .rulese
    · exact ⟨hb, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, h14, hk6, hr9,
        by show (s.regs.rdx.toBitVec + 2#64).toNat = 2 * nRul x; omega⟩
    · rw [hs0, hs1, hs2, hs3, show 2 * s.regs.rdx.toBitVec.toNat + 2 + 1 + 1 = 4 * nRul x by omega] at hm
      simp only [frameM, areaM]
      rw [BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
      xsep hm
    · simp only [mu, rank, nF]
      omega

open ConLecheX86.Prove.Env.InstallCv (rdx_next rdx_last bit_odd bit_even) in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The region of the cut `rulese`. -/
theorem r_rulese {k : Nat} (hk : XInfixAt code k) (x : CmE) (ar : Bool) (g : CmG) (Rf : SepProp) (ra : Int64)
    (t : MachineData) : (cuts x ar g Rf ra t).Region (Out x ar Rf ra t) .rulese := by
  xenter hk
  obtain ⟨hb, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, h14, hk6, hr9, hdx⟩ := hpre
  have hsrc := hfx.2.2.1
  have hsi : s.regs.rsi.toBitVec = x.D := by rw [hb.2.2.2.2.2.2.1]; exact hfx.1.2.2.1
  have hd6 : RdFrom x.src (s.regs.rsi.toBitVec + 48#64) .W64 (dwW x 6) := by
    have := (hsrc.1 6 (by rw [hsrc.2.1]; omega)).1
    rw [hsi]; exact this
  have hd6' := hd6.2
  simp only [frameM, areaM] at hmem ⊢
  have hO := RRec.outA_len_rec x ar g hk6 hsrc.2.2.2.1 (fun hF => ⟨((hsrc.2.2.2.2.2 hk6).2 hF).2.1,
    ((hsrc.2.2.2.2.2 hk6).2 hF).2.2⟩)
  have hOF := RRec.outA_le x ar g hO hfit
  have hr9a : s.regs.r9.toBitVec = s.regs.rax.toBitVec + 48#64 + BitVec.ofNat 64 (4 * nL g) := by rw [hax]; exact hr9
  have hr9n : s.regs.r9.toBitVec + s.regs.rdx.toBitVec * 8#64 = s.regs.r9.toBitVec + BitVec.ofNat 64 (4 * (4 * nRul x)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  cases hF : hasFire x
  ·
    have hOn := RRec.outA_len_nofire x ar g hk6 hF
    xrun hk
    all_goals first
      | (exfalso; have := RRec.fire_of_ne (by assumption); rw [hF] at this; exact Bool.false_ne_true this)
      | skip
    · xend
      obtain ⟨hsp, hsaved, hdf, hkept, hal, hstk, hsi', hrS⟩ := hb
      refine ret_out (b := nF x g) (j := 0) hfx hfit (by omega)
        (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hax ?_ hsi' ?_
      · show s.regs.r9.toBitVec + s.regs.rdx.toBitVec * 8#64 = _
        rw [hr9n, hr9, BitVec.add_assoc _ (BitVec.ofNat 64 (4 * nL g)), BitVec.ofNat_add_ofNat]
        congr 2; simp only [nF]; omega
      · rw [hsp] at hm
        rw [show nF x g = nL g + 4 * nRul x from rfl, ← areaM_next x ar g (hFin x ar g) (nL g) (4 * nRul x) s _
          hfit (by simp only [nF] at hOn; omega) ?_ hr9a ?_]
        · simp only [areaM]
          xsep hm
        · rfl
        · show s.regs.r9.toBitVec + s.regs.rdx.toBitVec * 8#64 = _
          exact hr9n
    · exact hb.2.2.2.2.2.2.2
  ·
    have hfw := (hsrc.2.2.2.2.2 hk6).2 hF
    have hOf := RRec.outA_len_fire x ar g hk6 hF
    have hFl := RRec.fireOut_len g hfw.2.1 hfw.2.2
    have hnf : nF x g + 2 + nLev g ≤ (outA x ar g).length := by simp only [rnd2] at hFl; omega
    have hfw0 : 0 < g.fw.length := by omega
    have h0 : RdFrom x.src (dwW x 6) .W64 (g.fw.getD 0 0#64) := by
      have := (hfw.1 0 hfw0).1; simp only [Nat.mul_zero, BitVec.add_zero] at this; exact this
    have h0' := h0.2
    have h4 : RdFrom x.src (dwW x 6 + 4#64) .W32 (((g.fw.getD 0 0#64) >>> 32).setWidth 32) := by
      have := (hfw.1 0 hfw0).2.2.1; simp only [Nat.mul_zero, Nat.zero_add] at this; exact this
    have h4' := h4.2
    have hnf2 : nL g + 4 * nRul x + 2 + nLev g ≤ (outA x ar g).length := hnf
    have hlen := RRec.restA_len x ar g (nL g) (4 * nRul x) (by omega) hOF
    have hr9f : s.regs.r9.toBitVec + s.regs.rdx.toBitVec * 8#64 = topA x ar + 48#64 + BitVec.ofNat 64 (4 * nF x g) := by
      rw [hr9n, hr9, BitVec.add_assoc _ (BitVec.ofNat 64 (4 * nL g)), BitVec.ofNat_add_ofNat]
      congr 2; simp only [nF]; omega
    have hw9 : WrOK s.regs.r9.toBitVec (4 * ((frA x ar).length - nL g)) := by
      have := hwT.sub (4 * nL g) (4 * ((frA x ar).length - nL g)) (by omega)
      rwa [hax, ← hr9] at this
    have hb2 : nL g + 4 * nRul x + 2 ≤ (frA x ar).length := by omega
    have hnl : (BitVec.setWidth 32 (g.fw.getD 0 0#64 >>> 32)).toNat = nLev g := by
      have := (halves_getD g.fw 0 hfw0).2
      simp only [Nat.mul_zero, Nat.zero_add] at this
      unfold nLev; rw [this]
    have hr8 : (BitVec.setWidth 64 (BitVec.setWidth 32 (g.fw.getD 0 0#64 >>> 32))).toNat = nLev g := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), hnl]
    have hv0 : (outA x ar g).getD (nL g + 4 * nRul x) 0#32 = BitVec.extractLsb' 0 32 (g.fw.getD 0 0#64) := by
      have := RRec.outA_nF x ar g hk6 hF 0
      rw [Nat.add_zero] at this
      exact this.trans (RRec.fire_w0 g).1
    have hv1 : (outA x ar g).getD (nL g + (4 * nRul x + 1)) 0#32 = BitVec.extractLsb' 32 32 (g.fw.getD 0 0#64) := by
      have := RRec.outA_nF x ar g hk6 hF 1
      rw [show nF x g + 1 = nL g + (4 * nRul x + 1) by simp only [nF]; omega] at this
      exact this.trans (RRec.fire_w0 g).2
    have hs1 := RRec.restA_set x ar g (nL g) (4 * nRul x) _ (by omega) hOF hv0
    have hs2 := RRec.restA_set x ar g (nL g) (4 * nRul x + 1) _ (by omega) hOF hv1
    rw [show 4 * nRul x + 1 + 1 = 4 * nRul x + 2 by omega] at hs2
    xrun hk
    all_goals first
      | (exfalso; have := RRec.nofire_of_eq (by assumption); rw [hF] at this; exact Bool.false_ne_true this.symm)
      | skip
    ·
      have hz : nLev g = 0 := by
        have h := congrArg BitVec.toNat (show BitVec.setWidth 64 (BitVec.setWidth 32 (g.fw.getD 0 0#64 >>> 32)) = 0#64
          by assumption)
        rw [hr8] at h; exact h
      xcut .lve
      · exact ⟨hb, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, h14, hk6, hF, rfl, hr9f, by rw [hz]⟩
      · rw [hdx, show 2 * (2 * nRul x) = 4 * nRul x by omega, show 4 * nRul x + 1 = 4 * nRul x + 1 from rfl, hs1, hs2]
          at hm
        simp only [frameM, areaM]
        rw [hz, hr9n, show nF x g = nL g + 4 * nRul x from rfl,
          ← RRec.shift_mem x ar g _ _ (nL g) (4 * nRul x) 2 _ hr9a (by omega)]
        rw [BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
        xsep hm
      · simp only [mu, rank]
        omega
    ·
      have hz : nLev g ≠ 0 := by
        intro h0
        have h := (show (BitVec.setWidth 64 (BitVec.setWidth 32 (g.fw.getD 0 0#64 >>> 32)) == 0#64) = false
          by assumption)
        have e : BitVec.setWidth 64 (BitVec.setWidth 32 (g.fw.getD 0 0#64 >>> 32)) = 0#64 :=
          BitVec.eq_of_toNat_eq (by rw [hr8, h0]; rfl)
        rw [e] at h; exact absurd h (by decide)
      xcut .lv
      · exact ⟨hb, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, h14, hk6, hF, rfl, hr9f, hr8, by first | omega | exact Nat.pos_of_ne_zero hz⟩
      · rw [hdx, show 2 * (2 * nRul x) = 4 * nRul x by omega, hs1, hs2] at hm
        simp only [frameM, areaM]
        rw [hr9n, show nF x g = nL g + 4 * nRul x from rfl,
          ← RRec.shift_mem x ar g _ _ (nL g) (4 * nRul x) 2 _ hr9a (by omega)]
        rw [BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
        xsep hm
      · simp only [mu, rank]
        omega

open ConLecheX86.Prove.Env.InstallCv (rdx_next rdx_last bit_odd bit_even) in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The region of the cut `lv`. -/
theorem r_lv {k : Nat} (hk : XInfixAt code k) (x : CmE) (ar : Bool) (g : CmG) (Rf : SepProp) (ra : Int64)
    (t : MachineData) : (cuts x ar g Rf ra t).Region (Out x ar Rf ra t) .lv := by
  xenter hk
  obtain ⟨hb, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, h14, hk6, hf, hcx, hr9, hr8, hdx⟩ := hpre
  have hsrc := hfx.2.2.1
  have hfw := (hsrc.2.2.2.2.2 hk6).2 hf
  have hO := RRec.outA_len_rec x ar g hk6 hsrc.2.2.2.1 (fun _ => ⟨hfw.2.1, hfw.2.2⟩)
  have hOF := RRec.outA_le x ar g hO hfit
  have hOf := RRec.outA_len_fire x ar g hk6 hf
  have hFl := RRec.fireOut_len g hfw.2.1 hfw.2.2
  have hlen := RRec.restA_len x ar g (nF x g) (2 + s.regs.rdx.toBitVec.toNat) (by simp only [rnd2] at hFl; omega) hOF
  have hb2 : nF x g + 2 + nLev g ≤ (frA x ar).length := by simp only [rnd2] at hFl; omega
  have hw9 : WrOK s.regs.r9.toBitVec (4 * ((frA x ar).length - nF x g)) := by
    have := hwT.sub (4 * nF x g) (4 * ((frA x ar).length - nF x g)) (by omega)
    rwa [hax, ← hr9] at this
  simp only [frameM, areaM] at hmem ⊢
  have h1 : RdFrom x.src (s.regs.rcx.toBitVec + s.regs.rdx.toBitVec * 4#64 + 8#64) .W32
      ((halves g.fw).getD (2 + s.regs.rdx.toBitVec.toNat) 0#32) := by
    have := srcWords_u32 hfw.1 (j := 2 + s.regs.rdx.toBitVec.toNat) (by omega)
    rwa [show s.regs.rcx.toBitVec + s.regs.rdx.toBitVec * 4#64 + 8#64 =
      dwW x 6 + BitVec.ofNat 64 (4 * (2 + s.regs.rdx.toBitVec.toNat)) by
        rw [hcx]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        omega]
  have h1' := h1.2
  have hpos : 0 < nLev g := by omega
  have hr8' : s.regs.r8.toBitVec.toNat = (nLev g - 1) + 1 := by omega
  have hdx' : s.regs.rdx.toBitVec.toNat < (nLev g - 1) + 1 := by omega
  have hv : (outA x ar g).getD (nF x g + (2 + s.regs.rdx.toBitVec.toNat)) 0#32 =
      (halves g.fw).getD (2 + s.regs.rdx.toBitVec.toNat) 0#32 := by
    rw [RRec.outA_nF _ _ _ hk6 hf, RRec.fire_lv g _ hdx hfw.2.1]
  have hset := RRec.restA_set x ar g (nF x g) (2 + s.regs.rdx.toBitVec.toNat) _
    (by simp only [rnd2] at hFl; omega) hOF hv
  have hnf : nF x g + 2 + nLev g ≤ (outA x ar g).length := by simp only [rnd2] at hFl; omega
  rw [show 2 + s.regs.rdx.toBitVec.toNat + 1 = 2 + (s.regs.rdx.toBitVec.toNat + 1) by omega] at hset
  xrun hk
  ·
    have ⟨hd1, hd2⟩ := rdx_next (by assumption) hr8' hdx'
    xcut .lv
    · exact ⟨hb, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, h14, hk6, hf, hcx, hr9, hr8, by rw [hd1]; omega⟩
    · rw [show s.regs.rdx.toBitVec.toNat + 2 = 2 + s.regs.rdx.toBitVec.toNat by omega, hset] at hm
      simp only [frameM, areaM]
      rw [hd1, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
      xsep hm
    · simp only [mu, rank]
      rw [hd1]
      omega
  ·
    have hl := rdx_last (by assumption) hr8' hdx'
    have hl1 : (s.regs.rdx.toBitVec + 1#64).toNat = nLev g := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    xcut .lve
    · exact ⟨hb, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, h14, hk6, hf, hcx, hr9, hl1⟩
    · rw [show s.regs.rdx.toBitVec.toNat + 2 = 2 + s.regs.rdx.toBitVec.toNat by omega, hset,
        show s.regs.rdx.toBitVec.toNat + 1 = nLev g by omega] at hm
      simp only [frameM, areaM]
      rw [BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
      xsep hm
    · simp only [mu, rank]
      omega

open ConLecheX86.Prove.Env.InstallCv (rdx_next rdx_last bit_odd bit_even) in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The region of the cut `lve`. -/
theorem r_lve {k : Nat} (hk : XInfixAt code k) (x : CmE) (ar : Bool) (g : CmG) (Rf : SepProp) (ra : Int64)
    (t : MachineData) : (cuts x ar g Rf ra t).Region (Out x ar Rf ra t) .lve := by
  xenter hk
  obtain ⟨hb, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, h14, hk6, hf, hcx, hr9, hdx⟩ := hpre
  have hsrc := hfx.2.2.1
  have hfw := (hsrc.2.2.2.2.2 hk6).2 hf
  have hO := RRec.outA_len_rec x ar g hk6 hsrc.2.2.2.1 (fun _ => ⟨hfw.2.1, hfw.2.2⟩)
  have hOF := RRec.outA_le x ar g hO hfit
  have hOf := RRec.outA_len_fire x ar g hk6 hf
  have hFl := RRec.fireOut_len g hfw.2.1 hfw.2.2
  have hnf : nF x g + 2 + rnd2 (nLev g) ≤ (outA x ar g).length := by omega
  have hlen := RRec.restA_len x ar g (nF x g) (2 + nLev g) (by simp only [rnd2] at hnf; omega) hOF
  have hw9 : WrOK s.regs.r9.toBitVec (4 * ((frA x ar).length - nF x g)) := by
    have := hwT.sub (4 * nF x g) (4 * ((frA x ar).length - nF x g)) (by omega)
    rwa [hax, ← hr9] at this
  simp only [frameM, areaM] at hmem ⊢
  have h0 := (hfw.1 0 (by omega)).2.2.2
  simp only [Nat.mul_zero, BitVec.add_zero] at h0
  rw [← hcx] at h0
  have h0' := h0.2
  have hnf' : nF x g + 2 + nLev g + nLev g % 2 ≤ (frA x ar).length := by simp only [rnd2] at hnf; omega
  rcases Nat.mod_two_eq_zero_or_one (nLev g) with hpar | hpar <;> by_cases hk1 : fireKind g = 1
  ·
    have hdp : s.regs.rdx.toBitVec.toNat % 2 = 0 := by omega
    have hfk := hfw.2.2 hk1
    have hp0 : RdFrom x.src (s.regs.rcx.toBitVec + s.regs.rdx.toBitVec * 4#64 + 8#64) .W32
        ((halves g.fw).getD (2 + rnd2 (nLev g)) 0#32) := by
      have := srcWords_u32 hfw.1 (j := 2 + rnd2 (nLev g)) (by omega)
      rwa [show s.regs.rcx.toBitVec + s.regs.rdx.toBitVec * 4#64 + 8#64 =
        dwW x 6 + BitVec.ofNat 64 (4 * (2 + rnd2 (nLev g))) by
          rw [hcx]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, rnd2]
          omega]
    have hp0' := hp0.2
    xrun hk
    all_goals first
      | (exfalso; have := bit_odd (by assumption); omega)
      | (exfalso; have := RRec.kind_ne (by assumption); unfold fireKind at hk1; omega)
      | skip
    xcut .pins
    · refine ⟨hb, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, h14, hk6, hf, hk1, ?_, ?_, ?_, by simp⟩
      · show s.regs.rcx.toBitVec + s.regs.rdx.toBitVec * 4#64 + 8#64 = dwW x 6 + BitVec.ofNat 64 (8 + 4 * rnd2 (nLev g))
        rw [hcx]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, rnd2]
        omega
      · show s.regs.r9.toBitVec + s.regs.rdx.toBitVec * 4#64 + 8#64 =
          topA x ar + 48#64 + BitVec.ofNat 64 (4 * (nF x g + 2 + rnd2 (nLev g)))
        rw [hr9]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, rnd2]
        omega
      · have := ((halves g.fw).getD (2 + rnd2 (nLev g)) 0#32).isLt
        rw [BitVec.toNat_add, BitVec.toNat_setWidth]; simp only [BitVec.toNat_ofNat]; unfold nPin; omega
    · rw [show nF x g + 2 + rnd2 (nLev g) = nF x g + (2 + nLev g) by simp only [rnd2]; omega]
      rw [← areaM_next x ar g (hFin x ar g) (nF x g) (2 + nLev g) s _ hfit (by simp only [rnd2] at hnf; omega)
        ?_ ?_ ?_]
      · simp only [frameM, areaM]
        rw [BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
        xsep hm
      · rfl
      · rw [hax]; exact hr9
      · show s.regs.r9.toBitVec + s.regs.rdx.toBitVec * 4#64 + 8#64 = s.regs.r9.toBitVec + BitVec.ofNat 64 (4 * (2 + nLev g))
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        omega
    · simp only [mu, rank, rnd2]
      omega
  ·
    have hdp : s.regs.rdx.toBitVec.toNat % 2 = 0 := by omega
    xrun hk
    all_goals first
      | (exfalso; have := bit_odd (by assumption); omega)
      | (exfalso; have := RRec.kind_eq (by assumption); unfold fireKind at hk1; omega)
      | skip
    · xend
      obtain ⟨hsp, hsaved, hdf, hkept, hal, hstk, hsi, hrS⟩ := hb
      refine ret_out (b := nF x g) (j := 2 + nLev g) hfx hfit ?_ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp])
        hdf hsaved hkept hax hr9 hsi ?_
      · simp only [hk1, if_false, rnd2] at hFl; omega
      · rw [hsp] at hm
        simp only [areaM]
        xsep hm
    · exact hb.2.2.2.2.2.2.2
  ·
    have hdp : s.regs.rdx.toBitVec.toNat % 2 = 1 := by omega
    have hfk := hfw.2.2 hk1
    have hv : (outA x ar g).getD (nF x g + (2 + nLev g)) 0#32 = 0#32 := by
      rw [RRec.outA_nF _ _ _ hk6 hf, RRec.fire_lvpad g hpar hfw.2.1]
    have hpad := RRec.restA_set x ar g (nF x g) (2 + nLev g) _ (by simp only [rnd2] at hnf; omega) hOF hv
    have hp1 : RdFrom x.src (s.regs.rcx.toBitVec + (s.regs.rdx.toBitVec + 1#64) * 4#64 + 8#64) .W32
        ((halves g.fw).getD (2 + rnd2 (nLev g)) 0#32) := by
      have := srcWords_u32 hfw.1 (j := 2 + rnd2 (nLev g)) (by omega)
      rwa [show s.regs.rcx.toBitVec + (s.regs.rdx.toBitVec + 1#64) * 4#64 + 8#64 =
        dwW x 6 + BitVec.ofNat 64 (4 * (2 + rnd2 (nLev g))) by
          rw [hcx]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, rnd2]
          omega]
    have hp1' := hp1.2
    xrun hk
    all_goals first
      | (exfalso; have := bit_even (by assumption); omega)
      | (exfalso; have := RRec.kind_ne (by assumption); unfold fireKind at hk1; omega)
      | skip
    xcut .pins
    · refine ⟨hb, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, h14, hk6, hf, hk1, ?_, ?_, ?_, by simp⟩
      · show s.regs.rcx.toBitVec + (s.regs.rdx.toBitVec + 1#64) * 4#64 + 8#64 =
          dwW x 6 + BitVec.ofNat 64 (8 + 4 * rnd2 (nLev g))
        rw [hcx]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, rnd2]
        omega
      · show s.regs.r9.toBitVec + (s.regs.rdx.toBitVec + 1#64) * 4#64 + 8#64 =
          topA x ar + 48#64 + BitVec.ofNat 64 (4 * (nF x g + 2 + rnd2 (nLev g)))
        rw [hr9]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, rnd2]
        omega
      · have := ((halves g.fw).getD (2 + rnd2 (nLev g)) 0#32).isLt
        rw [BitVec.toNat_add, BitVec.toNat_setWidth]; simp only [BitVec.toNat_ofNat]; unfold nPin; omega
    · rw [show s.regs.rdx.toBitVec.toNat + 2 = 2 + nLev g by omega, hpad] at hm
      rw [show nF x g + 2 + rnd2 (nLev g) = nF x g + (2 + nLev g + 1) by simp only [rnd2]; omega]
      rw [← areaM_next x ar g (hFin x ar g) (nF x g) (2 + nLev g + 1) s _ hfit
        (by simp only [rnd2] at hnf; omega) ?_ ?_ ?_]
      · simp only [frameM, areaM]
        rw [BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
        xsep hm
      · rfl
      · rw [hax]; exact hr9
      · show s.regs.r9.toBitVec + (s.regs.rdx.toBitVec + 1#64) * 4#64 + 8#64 =
          s.regs.r9.toBitVec + BitVec.ofNat 64 (4 * (2 + nLev g + 1))
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        omega
    · simp only [mu, rank, rnd2]
      omega
  ·
    have hdp : s.regs.rdx.toBitVec.toNat % 2 = 1 := by omega
    have hv : (outA x ar g).getD (nF x g + (2 + nLev g)) 0#32 = 0#32 := by
      rw [RRec.outA_nF _ _ _ hk6 hf, RRec.fire_lvpad g hpar hfw.2.1]
    have hpad := RRec.restA_set x ar g (nF x g) (2 + nLev g) _ (by simp only [rnd2] at hnf; omega) hOF hv
    xrun hk
    all_goals first
      | (exfalso; have := bit_even (by assumption); omega)
      | (exfalso; have := RRec.kind_eq (by assumption); unfold fireKind at hk1; omega)
      | skip
    · xend
      obtain ⟨hsp, hsaved, hdf, hkept, hal, hstk, hsi, hrS⟩ := hb
      rw [show s.regs.rdx.toBitVec.toNat + 2 = 2 + nLev g by omega, hpad] at hm
      refine ret_out (b := nF x g) (j := 2 + nLev g + 1) hfx hfit ?_
        (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hax hr9 hsi ?_
      · simp only [hk1, if_false, rnd2] at hFl; omega
      · rw [hsp] at hm
        simp only [areaM]
        xsep hm
    · exact hb.2.2.2.2.2.2.2

open ConLecheX86.Prove.Env.InstallCv (rdx_next rdx_last bit_odd bit_even) in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The region of the cut `pins`. -/
theorem r_pins {k : Nat} (hk : XInfixAt code k) (x : CmE) (ar : Bool) (g : CmG) (Rf : SepProp) (ra : Int64)
    (t : MachineData) : (cuts x ar g Rf ra t).Region (Out x ar Rf ra t) .pins := by
  xenter hk
  obtain ⟨hb, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, h14, hk6, hf, hfk, hcx, hr9, hr8, hdx⟩ := hpre
  have hsrc := hfx.2.2.1
  have hfw := (hsrc.2.2.2.2.2 hk6).2 hf
  have hfw2 := hfw.2.2 hfk
  have hO := RRec.outA_len_rec x ar g hk6 hsrc.2.2.2.1 (fun _ => ⟨hfw.2.1, hfw.2.2⟩)
  have hOF := RRec.outA_le x ar g hO hfit
  have hOf := RRec.outA_len_fire x ar g hk6 hf
  have hFl := RRec.fireOut_len g hfw.2.1 hfw.2.2
  rw [if_pos hfk] at hFl
  simp only [frameM, areaM] at hmem ⊢
  have h1 : RdFrom x.src (s.regs.rcx.toBitVec + s.regs.rdx.toBitVec * 4#64) .W32
      ((halves g.fw).getD (2 + rnd2 (nLev g) + s.regs.rdx.toBitVec.toNat) 0#32) := by
    have := srcWords_u32 hfw.1 (j := 2 + rnd2 (nLev g) + s.regs.rdx.toBitVec.toNat) (by omega)
    rwa [show s.regs.rcx.toBitVec + s.regs.rdx.toBitVec * 4#64 =
      dwW x 6 + BitVec.ofNat 64 (4 * (2 + rnd2 (nLev g) + s.regs.rdx.toBitVec.toNat)) by
        rw [hcx]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        omega]
  have h1' := h1.2
  have hv : (outA x ar g).getD (nF x g + 2 + rnd2 (nLev g) + s.regs.rdx.toBitVec.toNat) 0#32 =
      (halves g.fw).getD (2 + rnd2 (nLev g) + s.regs.rdx.toBitVec.toNat) 0#32 := by
    rw [show nF x g + 2 + rnd2 (nLev g) + s.regs.rdx.toBitVec.toNat =
      nF x g + (2 + rnd2 (nLev g) + s.regs.rdx.toBitVec.toNat) by omega,
      RRec.outA_nF _ _ _ hk6 hf, RRec.fire_pin g hfk _ hdx hfw.2.1 hfw2]
  have hset := RRec.restA_set x ar g (nF x g + 2 + rnd2 (nLev g)) s.regs.rdx.toBitVec.toNat _
    (by omega) hOF hv
  have hlen := RRec.restA_len x ar g (nF x g + 2 + rnd2 (nLev g)) s.regs.rdx.toBitVec.toNat (by omega) hOF
  have hw9 : WrOK s.regs.r9.toBitVec (4 * ((frA x ar).length - (nF x g + 2 + rnd2 (nLev g)))) := by
    have := hwT.sub (4 * (nF x g + 2 + rnd2 (nLev g))) (4 * ((frA x ar).length - (nF x g + 2 + rnd2 (nLev g))))
      (by omega)
    rwa [hax, ← hr9] at this
  have hr8' : s.regs.r8.toBitVec.toNat = nPin g + 1 := hr8
  have hdx' : s.regs.rdx.toBitVec.toNat < nPin g + 1 := by omega
  have hO1 : nF x g + 2 + rnd2 (nLev g) + nPin g + 1 ≤ (outA x ar g).length := by
    rw [hOf, hFl]; split <;> omega
  have hO2 : nPin g % 2 = 0 → nF x g + 2 + rnd2 (nLev g) + (nPin g + 2) = (outA x ar g).length := by
    intro he; rw [hOf, hFl, if_pos he]; omega
  have hO3 : nPin g % 2 = 1 → nF x g + 2 + rnd2 (nLev g) + (nPin g + 1) = (outA x ar g).length := by
    intro he; rw [hOf, hFl, if_neg (by omega)]; omega
  xrun hk
  ·
    have ⟨hd1, hd2⟩ := rdx_next (by assumption) hr8' hdx'
    xcut .pins
    · exact ⟨hb, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, h14, hk6, hf, hfk, hcx, hr9, hr8, by rw [hd1]; omega⟩
    · rw [hset] at hm
      simp only [frameM, areaM]
      rw [hd1, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
      xsep hm
    · simp only [mu, rank]; rw [hd1]; omega
  ·
    rename_i hl _ hodd
    have hl1 := rdx_last hl hr8' hdx'
    have ho := bit_odd hodd
    have hp1 : (s.regs.rdx.toBitVec + 1#64).toNat = nPin g + 1 := by rw [hl, hr8']
    have hev : nPin g % 2 = 0 := by omega
    have hbj := hO2 hev
    have hl2 : ((restA x ar g (nF x g + 2 + rnd2 (nLev g)) s.regs.rdx.toBitVec.toNat).set
        s.regs.rdx.toBitVec.toNat ((halves g.fw).getD (2 + rnd2 (nLev g) + s.regs.rdx.toBitVec.toNat) 0#32)).length =
        (frA x ar).length - (nF x g + 2 + rnd2 (nLev g)) := by
      rw [List.length_set, hlen]
    have hlt : (s.regs.rdx.toBitVec + 1#64).toNat < (frA x ar).length - (nF x g + 2 + rnd2 (nLev g)) := by omega
    have hv2 : (outA x ar g).getD (nF x g + 2 + rnd2 (nLev g) + (nPin g + 1)) 0#32 = 0#32 := by
      rw [show nF x g + 2 + rnd2 (nLev g) + (nPin g + 1) = nF x g + (2 + rnd2 (nLev g) + (nPin g + 1)) by omega,
        RRec.outA_nF _ _ _ hk6 hf, RRec.fire_pinpad g hfk hev hfw.2.1 hfw2]
    have hset2 := RRec.restA_set x ar g (nF x g + 2 + rnd2 (nLev g)) (nPin g + 1) _ (by omega) hOF hv2
    xrun hk
    · xend
      refine ret_out (b := nF x g + 2 + rnd2 (nLev g)) (j := nPin g + 2) hfx hfit (by omega)
        (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hb.1]) hb.2.2.1 hb.2.1 hb.2.2.2.1 hax hr9 hb.2.2.2.2.2.2.1 ?_
      rw [hset, hp1, hl1, hset2] at hm
      rw [hb.1] at hm
      simp only [areaM]
      xsep hm
    · exact hb.2.2.2.2.2.2.2
  ·
    rename_i hl _ hevb
    have hl1 := rdx_last hl hr8' hdx'
    have he := bit_even hevb
    have hp1 : (s.regs.rdx.toBitVec + 1#64).toNat = nPin g + 1 := by rw [hl, hr8']
    have hodd : nPin g % 2 = 1 := by omega
    have hbj := hO3 hodd
    xend
    refine ret_out (b := nF x g + 2 + rnd2 (nLev g)) (j := nPin g + 1) hfx hfit (by omega)
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hb.1]) hb.2.2.1 hb.2.1 hb.2.2.2.1 hax hr9 hb.2.2.2.2.2.2.1 ?_
    rw [hset, hl1] at hm
    rw [hb.1] at hm
    simp only [areaM]
    xsep hm
  · exact hb.2.2.2.2.2.2.2

end ConLecheX86.Prove.F11.Blk.CrecAny
