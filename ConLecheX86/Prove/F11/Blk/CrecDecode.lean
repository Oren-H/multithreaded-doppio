import ConLecheX86.Prove.F11.Blk.CrecSpec

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G2
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecOK ListAt listWords crecSize c5Of kindOf tableAt
  tableWords AgreeBelow)
open ConLecheX86.Prove.Env.Halves (halves join32 length_halves u32At_join32 append_toNat)

namespace ConLecheX86.Prove.F11.Blk

namespace CrecDecode

/-! ## Lists -/

theorem getD_app_left {α : Type} (l l' : List α) (d : α) (n : Nat) (h : n < l.length) :
    (l ++ l').getD n d = l.getD n d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_right {α : Type} (l l' : List α) (d : α) (n : Nat) (h : l.length ≤ n) :
    (l ++ l').getD n d = l'.getD (n - l.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem getD_take {α : Type} (l : List α) (d : α) (n k : Nat) (h : k < n) : (l.take n).getD k d = l.getD k d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]

theorem getD_drop {α : Type} (l : List α) (d : α) (n k : Nat) : (l.drop n).getD k d = l.getD (n + k) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- A list of pairs `[f i, g i]` for `i < n`. -/
theorem fm2_length (f g : Nat → BitVec 64) (n : Nat) :
    ((List.range n).flatMap fun i => [f i, g i]).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons, List.length_nil]
    omega

theorem fm2_getD (f g : Nat → BitVec 64) (n i : Nat) (hi : i < n) :
    ((List.range n).flatMap fun i => [f i, g i]).getD (2 * i) 0 = f i ∧
      ((List.range n).flatMap fun i => [f i, g i]).getD (2 * i + 1) 0 = g i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases h : i < n
    · rw [getD_app_left _ _ _ _ (by rw [fm2_length]; omega), getD_app_left _ _ _ _ (by rw [fm2_length]; omega)]
      exact ih h
    · have e : i = n := by omega
      subst e
      rw [getD_app_right _ _ _ _ (by rw [fm2_length]; omega), getD_app_right _ _ _ _ (by rw [fm2_length]; omega),
        fm2_length]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.sub_self,
        show 2 * i + 1 - 2 * i = 1 by omega]
      exact ⟨rfl, rfl⟩

/-! ## Words and halves -/

theorem fld_def' (w : BitVec 64) (lo n : Nat) : fld w lo n = w.toNat / 2 ^ lo % 2 ^ n := rfl

theorem pack_toNat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : (pack a b).toNat = a + b * 2 ^ 32 := by
  unfold pack; rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega

theorem fld_pack {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (lo n : Nat) :
    fld (pack a b) lo n = (a + b * 2 ^ 32) / 2 ^ lo % 2 ^ n := by
  rw [fld_def', pack_toNat ha hb]

theorem fld_pack_lo {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : fld (pack a b) 0 32 = a := by
  rw [fld_pack ha hb]; omega

theorem fld_pack_hi {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : fld (pack a b) 32 32 = b := by
  rw [fld_pack ha hb]; omega

theorem fld_ofNat {v : Nat} (hv : v < 2 ^ 64) (lo n : Nat) : fld (BitVec.ofNat 64 v) lo n = v / 2 ^ lo % 2 ^ n := by
  rw [fld_def', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]

theorem fld_zero (lo n : Nat) : fld (0#64) lo n = 0 := by
  simp [fld_def']

theorem extract_toNat (w : BitVec 64) (lo : Nat) : (w.extractLsb' lo 32).toNat = fld w lo 32 := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, fld_def']

theorem join_halves_word (w : BitVec 64) : w.extractLsb' 32 32 ++ w.extractLsb' 0 32 = w := by
  apply BitVec.eq_of_toNat_eq
  rw [append_toNat, extract_toNat, extract_toNat, fld_def', fld_def']
  have := w.isLt
  omega

theorem join32_halves (L : List (BitVec 64)) : join32 (halves L) = L := by
  induction L with
  | nil => rfl
  | cons w L ih => simp only [halves, join32, ih, join_halves_word]

theorem join32_append (A B : List (BitVec 32)) (h : A.length % 2 = 0) : join32 (A ++ B) = join32 A ++ join32 B := by
  induction A using join32.induct with
  | case1 => rfl
  | case2 a => simp at h
  | case3 a b r ih =>
    simp only [List.length_cons] at h
    simp only [List.cons_append, join32, List.cons_append, ih (by omega)]

theorem length_join32' (vs : List (BitVec 32)) (h : vs.length % 2 = 0) : (join32 vs).length = vs.length / 2 :=
  ConLecheX86.Prove.Env.Halves.length_join32 vs h

/-- The cell `k` of `halves ws` is a field of word `k / 2`. -/
theorem halves_getD (ws : List (BitVec 64)) (k : Nat) :
    ((halves ws).getD k 0).toNat = fld (ws.getD (k / 2) 0) (32 * (k % 2)) 32 := by
  induction ws generalizing k with
  | nil => simp [halves, fld_def']
  | cons w ws ih =>
    rcases k with _ | _ | k
    · simp only [halves, List.getD_cons_zero, extract_toNat, Nat.zero_div, Nat.zero_mod, Nat.mul_zero]
    · simp only [halves, List.getD_cons_succ, List.getD_cons_zero, extract_toNat,
        show (0 + 1) / 2 = 0 by rfl, show (0 + 1) % 2 = 1 by rfl, Nat.mul_one]
    · simp only [halves, List.getD_cons_succ]
      rw [ih k, show (k + 1 + 1) / 2 = k / 2 + 1 by omega, show (k + 1 + 1) % 2 = k % 2 by omega,
        List.getD_cons_succ]

/-- KCallees' `u32At` is a field. -/
theorem k_u32At_toNat (lw : List (BitVec 64)) (j : Nat) :
    (ConLecheX86.Prove.F11.u32At lw j).toNat = fld (lw.getD (j / 2) 0) (32 * (j % 2)) 32 := by
  unfold ConLecheX86.Prove.F11.u32At lo32 hi32
  split
  · rename_i h
    rw [h, BitVec.toNat_setWidth, fld_def']; simp
  · rename_i h
    rw [show j % 2 = 1 by omega, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      fld_def']
    simp

theorem halves_k_u32At (lw : List (BitVec 64)) (j : Nat) :
    ((halves lw).getD j 0).toNat = (ConLecheX86.Prove.F11.u32At lw j).toNat := by
  rw [halves_getD, k_u32At_toNat]

/-- Env's `u32At` of a run is a cell of its halves. -/
theorem halves_e_u32At (ws : List (BitVec 64)) (p m : Nat) :
    ((halves ws).getD (2 * p + m) 0).toNat = ConLecheX86.Prove.Env.u32At ws p m := by
  rw [halves_getD]; unfold ConLecheX86.Prove.Env.u32At
  rw [show (2 * p + m) / 2 = p + m / 2 by omega, show (2 * p + m) % 2 = m % 2 by omega]

/-! ## The copies' lengths and cells -/

theorem listOut_length (ws : List (BitVec 64)) (h : cntW ws + 1 ≤ 2 * ws.length) :
    (listOut ws).length = 2 * lw2 (cntW ws) := by
  unfold listOut
  split <;> simp only [List.length_append, List.length_take, length_halves, List.length_cons,
    List.length_nil, lw2] <;> omega

theorem listOut_getD (ws : List (BitVec 64)) (h : cntW ws + 1 ≤ 2 * ws.length) (k : Nat) (hk : k ≤ cntW ws) :
    (listOut ws).getD k 0 = (halves ws).getD k 0 := by
  unfold listOut
  rw [getD_app_left _ _ _ _ (by rw [List.length_take, length_halves]; omega), getD_take _ _ _ _ (by omega)]

theorem tabOut_length (g : CmG) (h : 4 + nFld g ≤ 2 * g.tw.length) : (tabOut g).length = 2 * ((nFld g + 5) / 2) := by
  unfold tabOut
  split <;> simp only [halves, List.length_append, List.length_cons, List.length_nil, List.length_take,
    List.length_drop, length_halves] <;> omega

theorem rulesOut_length (g : CmG) (n fire : Nat) : (rulesOut g n fire).length = 4 * n := by
  unfold rulesOut
  rw [length_halves, fm2_length]; omega

theorem fireOut_length (g : CmG) (h1 : 2 + nLev g ≤ 2 * g.fw.length)
    (h2 : fireKind g = 1 → 2 + rnd2 (nLev g) + nPin g + 1 ≤ 2 * g.fw.length) :
    (fireOut g).length = 2 * ((nLev g + 3) / 2 + (if fireKind g = 1 then lw2 (nPin g) else 0)) := by
  unfold fireOut
  by_cases hk : fireKind g = 1
  · have h2' := h2 hk
    simp only [rnd2] at h2'
    rw [ite_eq_left hk, ite_eq_left hk]
    split <;> split <;> simp only [halves, List.length_append, List.length_cons, List.length_nil, List.length_take,
      List.length_drop, length_halves, rnd2, lw2] <;> omega
  · rw [ite_eq_right hk, ite_eq_right hk]
    split <;> simp only [halves, List.length_append, List.length_cons, List.length_nil, List.length_take,
      List.length_drop, length_halves] <;> omega

end CrecDecode

open CrecDecode in
theorem tailOut_length' (x : CmE) (ar : Bool) (g : CmG) (o : Nat)
    (hb : cntW g.lw + 1 ≤ 2 * g.lw.length ∧
      (kindB x = 4 → cntW g.aw + 1 ≤ 2 * g.aw.length ∧ cntW g.cw + 1 ≤ 2 * g.cw.length ∧
        (hasTab x ar = true → 4 + nFld g ≤ 2 * g.tw.length)) ∧
      (kindB x = 6 → (hasFire x = true → 2 + nLev g ≤ 2 * g.fw.length ∧
        (fireKind g = 1 → 2 + rnd2 (nLev g) + nPin g + 1 ≤ 2 * g.fw.length)))) :
    (tailOut x ar g o).length = 2 * (szOf x ar g - 6) := by
  obtain ⟨h1, h4, h6⟩ := hb
  unfold tailOut szOf
  by_cases k4 : kindB x = 4
  · obtain ⟨ha, hc, ht⟩ := h4 k4
    rw [ite_eq_left k4, ite_eq_left k4]
    simp only [List.length_append, listOut_length _ h1, listOut_length _ ha, listOut_length _ hc]
    cases hT : hasTab x ar
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil]; omega
    · simp only [↓reduceIte, tabOut_length g (ht hT)]; omega
  · rw [ite_eq_right k4, ite_eq_right k4]
    by_cases k6 : kindB x = 6
    · rw [ite_eq_left k6, ite_eq_left k6]
      simp only [List.length_append, listOut_length _ h1, rulesOut_length]
      cases hF : hasFire x
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil]; omega
      · obtain ⟨hf1, hf2⟩ := h6 k6 hF
        simp only [↓reduceIte, fireOut_length g hf1 hf2]
        split <;> omega
    · rw [ite_eq_right k6, ite_eq_right k6, listOut_length _ h1]; omega

namespace CrecDecode

/-! ## Reading the image: header words, tail words, tail cells -/

/-- The words `L` from word `p` of `ws`. -/
def SegW (ws : List (BitVec 64)) (p : Nat) (L : List (BitVec 64)) : Prop :=
  ∀ k, k < L.length → ws.getD (p + k) 0 = L.getD k 0

/-- The u32 cells `L` from word `p` of `ws` (Env's `u32At`). -/
def Seg (ws : List (BitVec 64)) (p : Nat) (L : List (BitVec 32)) : Prop :=
  ∀ m, m < L.length → ConLecheX86.Prove.Env.u32At ws p m = (L.getD m 0).toNat

theorem u32At_shift (ws : List (BitVec 64)) (p a m : Nat) :
    ConLecheX86.Prove.Env.u32At ws (p + a) m = ConLecheX86.Prove.Env.u32At ws p (2 * a + m) := by
  unfold ConLecheX86.Prove.Env.u32At
  rw [show p + (2 * a + m) / 2 = p + a + m / 2 by omega, show (2 * a + m) % 2 = m % 2 by omega]

theorem Seg.left {ws : List (BitVec 64)} {p : Nat} {A B : List (BitVec 32)} (h : Seg ws p (A ++ B)) : Seg ws p A :=
  fun m hm => by rw [h m (by rw [List.length_append]; omega), getD_app_left _ _ _ _ hm]

theorem Seg.right {ws : List (BitVec 64)} {p : Nat} {A B : List (BitVec 32)} (h : Seg ws p (A ++ B))
    (hA : A.length % 2 = 0) : Seg ws (p + A.length / 2) B := fun m hm => by
  rw [u32At_shift, h _ (by rw [List.length_append]; omega), getD_app_right _ _ _ _ (by omega),
    show 2 * (A.length / 2) + m - A.length = m by omega]

theorem SegW.left {ws : List (BitVec 64)} {p : Nat} {A B : List (BitVec 64)} (h : SegW ws p (A ++ B)) :
    SegW ws p A := fun k hk => by rw [h k (by rw [List.length_append]; omega), getD_app_left _ _ _ _ hk]

theorem SegW.right {ws : List (BitVec 64)} {p : Nat} {A B : List (BitVec 64)} (h : SegW ws p (A ++ B)) :
    SegW ws (p + A.length) B := fun k hk => by
  rw [Nat.add_assoc, h _ (by rw [List.length_append]; omega), getD_app_right _ _ _ _ (by omega),
    Nat.add_sub_cancel_left]

theorem SegJ.right {ws : List (BitVec 64)} {p : Nat} {A B : List (BitVec 32)} (h : SegW ws p (join32 (A ++ B)))
    (hA : A.length % 2 = 0) : SegW ws (p + A.length / 2) (join32 B) := by
  rw [join32_append A B hA] at h
  have := SegW.right h
  rwa [length_join32' A hA] at this

theorem SegJ.left {ws : List (BitVec 64)} {p : Nat} {A B : List (BitVec 32)} (h : SegW ws p (join32 (A ++ B)))
    (hA : A.length % 2 = 0) : SegW ws p (join32 A) := by
  rw [join32_append A B hA] at h
  exact SegW.left h

/-- The three views of `A ++ H ++ join32 T ++ R` (`A` of length `o`, six header words `H`). -/
theorem img_parts (A H R : List (BitVec 64)) (T : List (BitVec 32)) (o : Nat) (hA : A.length = o)
    (hH : H.length = 6) (hT : T.length % 2 = 0) :
    SegW (A ++ H ++ join32 T ++ R) o H ∧ SegW (A ++ H ++ join32 T ++ R) (o + 6) (join32 T) ∧
      Seg (A ++ H ++ join32 T ++ R) (o + 6) T := by
  have hJ := length_join32' T hT
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun m hm => ?_⟩
  · rw [getD_app_left _ _ _ _ (by simp only [List.length_append]; omega),
      getD_app_left _ _ _ _ (by simp only [List.length_append]; omega),
      getD_app_right _ _ _ _ (by omega), show o + k - A.length = k by omega]
  · rw [getD_app_left _ _ _ _ (by simp only [List.length_append]; omega),
      getD_app_right _ _ _ _ (by simp only [List.length_append]; omega),
      show o + 6 + k - (A ++ H).length = k by simp only [List.length_append]; omega]
  · unfold ConLecheX86.Prove.Env.u32At
    rw [getD_app_left _ _ _ _ (by simp only [List.length_append]; omega),
      getD_app_right _ _ _ _ (by simp only [List.length_append]; omega),
      show o + 6 + m / 2 - (A ++ H).length = m / 2 by simp only [List.length_append]; omega,
      ← extract_toNat, u32At_join32 T hT m hm]

/-- The image's length, its words below `o` and from `o + sz`. -/
theorem img_frame (ws H : List (BitVec 64)) (T : List (BitVec 32)) (o sz : Nat) (hH : H.length = 6)
    (hT : T.length = 2 * (sz - 6)) (h6 : 6 ≤ sz) (hroom : o + sz ≤ ws.length) :
    (ws.take o ++ H ++ join32 T ++ ws.drop (o + sz)).length = ws.length ∧
      AgreeBelow ws (ws.take o ++ H ++ join32 T ++ ws.drop (o + sz)) o ∧
      (∀ j, o + sz ≤ j → (ws.take o ++ H ++ join32 T ++ ws.drop (o + sz)).getD j 0#64 = ws.getD j 0#64) := by
  have hJ := length_join32' T (by omega)
  refine ⟨?_, fun j hj => ?_, fun j hj => ?_⟩
  · simp only [List.length_append, List.length_take, List.length_drop, hH, hJ]; omega
  · rw [getD_app_left _ _ _ _ (by simp only [List.length_append, List.length_take]; omega),
      getD_app_left _ _ _ _ (by simp only [List.length_append, List.length_take]; omega),
      getD_app_left _ _ _ _ (by simp only [List.length_take]; omega), getD_take _ _ _ _ hj]
  · rw [getD_app_right _ _ _ _ (by simp only [List.length_append, List.length_take, hH, hJ]; omega), getD_drop]
    congr 1
    simp only [List.length_append, List.length_take, hH, hJ]; omega

/-! ## The descriptor's and the sources' facts -/

open ConLecheX86.Prove.Env (BitIs FlagsAt KindAt RuleAt FireAt)

theorem lo32_toNat (dw : List (BitVec 64)) (j : Nat) : (lo32 dw j).toNat = (dw.getD j 0#64).toNat % 2 ^ 32 := by
  unfold lo32; rw [BitVec.toNat_setWidth]

theorem hi32_toNat (dw : List (BitVec 64)) (j : Nat) : (hi32 dw j).toNat = (dw.getD j 0#64).toNat / 2 ^ 32 := by
  unfold hi32; rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := (dw.getD j 0#64).isLt; omega

theorem fld_lo32 (w : BitVec 64) : fld w 0 32 = w.toNat % 2 ^ 32 := by
  rw [fld_def', Nat.pow_zero, Nat.div_one]

theorem cntW_of_lps {hs : List Handle} {lw : List (BitVec 64)} (h : LpsAt hs lw) : cntW lw = hs.length := by
  unfold cntW; show ((halves lw).getD 0 0).toNat = _; rw [halves_k_u32At]; exact h.2.1

theorem lps_bound {hs : List Handle} {lw : List (BitVec 64)} (h : LpsAt hs lw) : cntW lw + 1 ≤ 2 * lw.length := by
  rw [cntW_of_lps h, h.1]; omega

/-- **A counted list read in the image**: the copy `listOut lw` of a counted list `lw` at word `p`. -/
theorem listAt_of_seg {ws : List (BitVec 64)} {lim p : Nat} {hs : List Handle} {lw : List (BitVec 64)}
    (h : Seg ws p (listOut lw)) (hL : LpsAt hs lw) (hlim : p + listWords hs.length ≤ lim) : ListAt ws lim p hs := by
  have hc := cntW_of_lps hL
  have hb := lps_bound hL
  have hlen := listOut_length lw hb
  simp only [lw2] at hlen
  refine ⟨hlim, ?_, ?_⟩
  · rw [h 0 (by omega), listOut_getD lw hb 0 (by omega), halves_k_u32At]; exact hL.2.1
  · intro i hi
    rw [h (i + 1) (by omega), listOut_getD lw hb (i + 1) (by omega), halves_k_u32At]; exact hL.2.2 i hi

theorem descA_G {ar : Bool} {b : Blk} {R : RO} {W : WR} {dw : List (BitVec 64)} {tb : Option ProjTableH}
    {fv : RecRuleFireH} {c : CInfoH} (h : DescAtA ar b R W dw tb fv c) : DescAtG b R W dw c := by
  cases ar
  · exact h.1.1
  · exact h.1.1

theorem ind_word0 {V sz : Nat} (caps : IndCapsH)
    (hV : V = 4 + 2 ^ 16 * caps.eta.toNat + 2 ^ 17 * caps.neverZero.toNat + indFlagBits caps.flags)
    (hsz : sz < 2 ^ 32) :
    V % 256 = 4 ∧ fld (pack (V % 2 ^ 32) sz) 0 8 = 4 ∧ BitIs (pack (V % 2 ^ 32) sz) 16 caps.eta ∧
      BitIs (pack (V % 2 ^ 32) sz) 17 caps.neverZero ∧ FlagsAt (pack (V % 2 ^ 32) sz) caps.flags := by
  have hlt : V % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have he := Bool.toNat_le caps.eta
  have hz := Bool.toNat_le caps.neverZero
  unfold BitIs
  simp only [fld_pack hlt hsz]
  cases hf : caps.flags with
  | none =>
    rw [hf] at hV
    simp only [indFlagBits] at hV
    simp only [FlagsAt, fld_pack hlt hsz]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  | some fl =>
    rw [hf] at hV
    simp only [indFlagBits] at hV
    have h1 := Bool.toNat_le fl.isImpredicative
    have h2 := Bool.toNat_le fl.isK
    have h3 := Bool.toNat_le fl.hasProjections
    have h4 := Bool.toNat_le fl.hasEta
    have h5 := Bool.toNat_le fl.hasLargeElim
    simp only [FlagsAt, BitIs, fld_pack hlt hsz]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem kindB_ind {x : CmE} {caps : IndCapsH}
    (hV : (x.dw.getD 0 0#64).toNat = 4 + 2 ^ 16 * caps.eta.toNat + 2 ^ 17 * caps.neverZero.toNat +
      indFlagBits caps.flags) : kindB x = 4 :=
  (ind_word0 caps hV (sz := 0) (Nat.two_pow_pos 32)).1

theorem kindB_rec {x : CmE} {isK : Bool} (hV : (x.dw.getD 0 0#64).toNat = 6 + 2 ^ 8 * isK.toNat) : kindB x = 6 := by
  unfold kindB dwW; rw [hV]; have := Bool.toNat_le isK; omega

theorem kindB_ctor {x : CmE} (hV : x.dw.getD 0 0#64 = 5#64) : kindB x = 5 := by
  unfold kindB dwW; rw [hV]; rfl

theorem hasTab_iff (x : CmE) (ar : Bool) : hasTab x ar = true ↔ kindB x = 4 ∧ ar = true ∧ dwW x 6 ≠ 0#64 := by
  unfold hasTab; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc]

theorem hasFire_iff (x : CmE) : hasFire x = true ↔ dwW x 6 ≠ 0#64 := by
  unfold hasFire; simp only [bne_iff_ne]

/-- No table: `hasTab` is false. -/
theorem tab_none {x : CmE} {ar : Bool} (hD : DescAtA ar x.b x.R x.W x.dw none x.fv x.c) :
    hasTab x ar = false := by
  cases ar with
  | false => simp [hasTab]
  | true =>
    obtain ⟨hDG, hm⟩ := hD.1
    rcases hc : x.c with cv | cv | cv | ⟨cv, caps⟩ | ⟨cv, nP, nF, T⟩ | ⟨cv, mI, rP, isK, rules⟩
    · rw [hc] at hDG; exact hDG.elim
    · rw [hc] at hDG; exact hDG.elim
    · rw [hc] at hDG; exact hDG.elim
    · rw [hc] at hm
      have hm' : x.dw.getD 6 0#64 = 0#64 := hm
      cases h : hasTab x true
      · rfl
      · exact absurd hm' ((hasTab_iff x true).1 h).2.2
    · rw [hc] at hDG
      have hk := kindB_ctor hDG.2.1
      cases h : hasTab x true
      · rfl
      · have := ((hasTab_iff x true).1 h).1; omega
    · rw [hc] at hDG
      have hk := kindB_rec hDG.2.1
      cases h : hasTab x true
      · rfl
      · have := ((hasTab_iff x true).1 h).1; omega

/-- A table: area 1, an IND, word 6 not zero. -/
theorem tab_some {x : CmE} {ar : Bool} {t : ProjTableH}
    (hD : DescAtA ar x.b x.R x.W x.dw (some t) x.fv x.c) :
    ar = true ∧ (∃ cv caps, x.c = .indInfo cv caps) ∧ dwW x 6 ≠ 0#64 := by
  cases ar with
  | false => exact absurd hD.1.2 (by simp)
  | true =>
    obtain ⟨_, hm⟩ := hD.1
    rcases hc : x.c with cv | cv | cv | ⟨cv, caps⟩ | ⟨cv, nP, nF, T⟩ | ⟨cv, mI, rP, isK, rules⟩
    · rw [hc] at hm; exact hm.elim
    · rw [hc] at hm; exact hm.elim
    · rw [hc] at hm; exact hm.elim
    · rw [hc] at hm; exact ⟨rfl, ⟨cv, caps, rfl⟩, hm.1⟩
    · rw [hc] at hm; exact hm.elim
    · rw [hc] at hm; exact hm.elim

theorem nLev_eq (g : CmG) : nLev g = fld (g.fw.getD 0 0#64) 32 32 := by
  unfold nLev; show ((halves g.fw).getD 1 0).toNat = fld (g.fw.getD 0 0) 32 32; rw [halves_getD]

theorem nFld_eq (g : CmG) : nFld g = fld (g.tw.getD 0 0#64) 32 32 := by
  unfold nFld; show ((halves g.tw).getD 1 0).toNat = fld (g.tw.getD 0 0) 32 32; rw [halves_getD]

theorem fireKind_eq (g : CmG) : fireKind g = fld (g.fw.getD 0 0#64) 0 8 := by
  unfold fireKind; rw [fld_def', Nat.pow_zero, Nat.div_one]

theorem nPin_eq (g : CmG) (L : Nat) (hL : nLev g = L) :
    nPin g = ConLecheX86.Prove.Env.u32At g.fw (1 + (L + 1) / 2) 0 := by
  unfold nPin; rw [hL]; show ((halves g.fw).getD _ 0).toNat = _; rw [← halves_e_u32At]
  congr 2; simp only [rnd2]; omega

theorem fire_facts (g : CmG) (f : RecRuleFireH) (hFW : FireW g.fw f) :
    2 + nLev g ≤ 2 * g.fw.length ∧ (fireKind g = 1 → 2 + rnd2 (nLev g) + nPin g + 1 ≤ 2 * g.fw.length) := by
  cases f with
  | plain => exact hFW.elim
  | levels lvls =>
    obtain ⟨hlen, hk2, hL, _⟩ := hFW
    have hnl : nLev g = lvls.length := by rw [nLev_eq]; exact hL
    have hfk : fireKind g = 2 := by rw [fireKind_eq]; exact hk2
    refine ⟨by omega, fun h => by omega⟩
  | nested lvls pins =>
    obtain ⟨hlen, hk1, hL, _, hP⟩ := hFW
    have hnl : nLev g = lvls.length := by rw [nLev_eq]; exact hL
    have hnp : nPin g = pins.length := by rw [nPin_eq g _ hnl]; exact hP.2.1
    unfold listWords at hlen
    refine ⟨by omega, fun _ => by simp only [rnd2]; omega⟩

theorem bounds_of (x : CmE) (ar : Bool) (g : CmG) (hD : DescAtA ar x.b x.R x.W x.dw x.tb x.fv x.c)
    (hG : GOK x g) :
    cntW g.lw + 1 ≤ 2 * g.lw.length ∧
      (kindB x = 4 → cntW g.aw + 1 ≤ 2 * g.aw.length ∧ cntW g.cw + 1 ≤ 2 * g.cw.length ∧
        (hasTab x ar = true → 4 + nFld g ≤ 2 * g.tw.length)) ∧
      (kindB x = 6 → (hasFire x = true → 2 + nLev g ≤ 2 * g.fw.length ∧
        (fireKind g = 1 → 2 + rnd2 (nLev g) + nPin g + 1 ≤ 2 * g.fw.length))) := by
  have hDG := descA_G hD
  refine ⟨lps_bound hG.1, ?_, ?_⟩
  · intro hk
    unfold GOK at hG
    rcases hc : x.c with cv | cv | cv | ⟨cv, caps⟩ | ⟨cv, nP, nF, T⟩ | ⟨cv, mI, rP, isK, rules⟩
    · rw [hc] at hDG; exact hDG.elim
    · rw [hc] at hDG; exact hDG.elim
    · rw [hc] at hDG; exact hDG.elim
    · rw [hc] at hG
      obtain ⟨_, hLa, hLc, htw⟩ := hG
      refine ⟨lps_bound hLa, lps_bound hLc, fun hT => ?_⟩
      rcases htb : x.tb with _ | t
      · rw [htb] at hD; rw [tab_none hD] at hT; exact absurd hT (by simp)
      · rw [htb] at htw
        obtain ⟨hl, _, hnf, _⟩ := htw
        rw [nFld_eq, hnf, hl]; unfold tableWords; omega
    · rw [hc] at hDG; have := kindB_ctor hDG.2.1; omega
    · rw [hc] at hDG; have := kindB_rec hDG.2.1; omega
  · intro hk hF
    unfold GOK at hG
    rcases hc : x.c with cv | cv | cv | ⟨cv, caps⟩ | ⟨cv, nP, nF, T⟩ | ⟨cv, mI, rP, isK, rules⟩
    · rw [hc] at hDG; exact hDG.elim
    · rw [hc] at hDG; exact hDG.elim
    · rw [hc] at hDG; exact hDG.elim
    · rw [hc] at hDG; have := kindB_ind hDG.2.1; omega
    · rw [hc] at hDG; have := kindB_ctor hDG.2.1; omega
    · rw [hc] at hG
      obtain ⟨_, _, hfire⟩ := hG
      obtain ⟨hFW, _⟩ := hfire ((hasFire_iff x).1 hF)
      exact fire_facts g x.fv hFW

/-! ## The header words -/

theorem hdr_words {x : CmE} {ar : Bool} {g : CmG} {o sz : Nat} {ws' : List (BitVec 64)}
    (hH : SegW ws' o (hdrOut x ar g o sz)) :
    ws'.getD o 0 = pack ((dwW x 0).toNat % 2 ^ 32) sz ∧
    ws'.getD (o + 1) 0 = pack ((dwW x 1).toNat % 2 ^ 32) (o + 6) ∧
    ws'.getD (o + 2) 0 = (if kindB x = 4 ∨ kindB x = 6 then BitVec.ofNat 64 ((dwW x 1).toNat / 2 ^ 32)
      else pack ((dwW x 1).toNat / 2 ^ 32) ((dwW x 4).toNat % 2 ^ 32)) ∧
    ws'.getD (o + 3) 0 = dwW x 3 ∧
    ws'.getD (o + 4) 0 = (if kindB x = 4 then pack (offA g o) (offC g o)
      else if kindB x = 6 then pack (nRul x) (offA g o) else 0#64) ∧
    ws'.getD (o + 5) 0 = (if hasTab x ar then BitVec.ofNat 64 (offT g o) else 0#64) := by
  have hl : (hdrOut x ar g o sz).length = 6 := rfl
  exact ⟨hH 0 (by omega), hH 1 (by omega), hH 2 (by omega), hH 3 (by omega), hH 4 (by omega), hH 5 (by omega)⟩

theorem tail_lw_seg {x : CmE} {ar : Bool} {g : CmG} {o : Nat} {ws' : List (BitVec 64)}
    (hS : Seg ws' (o + 6) (tailOut x ar g o)) : Seg ws' (o + 6) (listOut g.lw) := by
  unfold tailOut at hS
  split at hS
  · rw [List.append_assoc, List.append_assoc] at hS; exact hS.left
  · split at hS
    · rw [List.append_assoc] at hS; exact hS.left
    · exact hS

theorem szOf_ge (x : CmE) (ar : Bool) (g : CmG) : 6 + lw2 (cntW g.lw) ≤ szOf x ar g := by
  unfold szOf; omega

/-- **The CREC's common words** (name, lps list, type) and its kind's words. -/
theorem crec_of (x : CmE) (ar : Bool) (g : CmG) (o : Nat) (ws' : List (BitVec 64)) (c : CInfoH)
    (hname : (lo32 x.dw 1).toNat = c.cv.name) (htype : (hi32 x.dw 1).toNat = c.cv.type) (hL : LpsAt c.cv.lps g.lw)
    (hsz : o + szOf x ar g < 2 ^ 32) (hH : SegW ws' o (hdrOut x ar g o (szOf x ar g)))
    (hS : Seg ws' (o + 6) (tailOut x ar g o)) (hK : KindAt ws' (o + szOf x ar g) o c) :
    CRecOK ws' (o + szOf x ar g) o c := by
  obtain ⟨_, h1, h2, _, _, _⟩ := hdr_words hH
  have h6 := szOf_ge x ar g
  have hw1 : (dwW x 1).toNat < 2 ^ 64 := (dwW x 1).isLt
  rw [lo32_toNat] at hname
  rw [hi32_toNat] at htype
  have htype' : (dwW x 1).toNat / 2 ^ 32 = c.cv.type := htype
  refine ⟨by omega, ?_, ?_, ?_, hK⟩
  · rw [h1, fld_pack_lo (Nat.mod_lt _ (by decide)) (by omega)]; exact hname
  · rw [h1, fld_pack_hi (Nat.mod_lt _ (by decide)) (by omega)]
    apply listAt_of_seg (tail_lw_seg hS) hL
    rw [cntW_of_lps hL] at h6; simp only [lw2] at h6; unfold listWords; omega
  · rw [h2]
    split
    · rw [fld_ofNat (by omega), Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by omega)]; exact htype'
    · rw [fld_pack_lo (by omega) (Nat.mod_lt _ (by decide))]; exact htype'

theorem rec_word0 {V sz : Nat} (isK : Bool) (hV : V = 6 + 2 ^ 8 * isK.toNat) (hsz : sz < 2 ^ 32) :
    fld (pack (V % 2 ^ 32) sz) 0 8 = 6 ∧ BitIs (pack (V % 2 ^ 32) sz) 8 isK := by
  have hlt : V % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have := Bool.toNat_le isK
  unfold BitIs; simp only [fld_pack hlt hsz]
  constructor <;> omega

/-! ## The kinds -/

theorem kind_ind (x : CmE) (ar : Bool) (g : CmG) (o : Nat) (ws' : List (BitVec 64)) (cv : CValH) (caps : IndCapsH)
    (hDG : DescAtG x.b x.R x.W x.dw (.indInfo cv caps))
    (hL1 : LpsAt cv.lps g.lw) (hLa : LpsAt caps.all g.aw) (hLc : LpsAt caps.ctors g.cw)
    (hsz : o + szOf x ar g < 2 ^ 32)
    (hH : SegW ws' o (hdrOut x ar g o (szOf x ar g)))
    (hS : Seg ws' (o + 6) (tailOut x ar g o)) :
    KindAt ws' (o + szOf x ar g) o (.indInfo cv caps) := by
  obtain ⟨_, hV, _, _, _, hW3, hnp, hni, _, _⟩ := hDG
  have hW3' : (dwW x 3).toNat = caps.nparams + 2 ^ 32 * caps.nIdx := hW3
  have hk : kindB x = 4 := kindB_ind hV
  obtain ⟨h0, _, _, h3, h4, _⟩ := hdr_words hH
  rw [ite_eq_left hk] at h4
  unfold tailOut at hS; rw [ite_eq_left hk] at hS
  have hb1 := lps_bound hL1
  have hba := lps_bound hLa
  have hbc := lps_bound hLc
  have e1 := listOut_length _ hb1
  have ea := listOut_length _ hba
  have ec := listOut_length _ hbc
  have hSa : Seg ws' (offA g o) (listOut g.aw) := (Seg.left (Seg.left hS)).right (by omega)
  have hSc : Seg ws' (offC g o) (listOut g.cw) := by
    have := (Seg.left hS).right (by rw [List.length_append]; omega)
    rwa [show o + 6 + (listOut g.lw ++ listOut g.aw).length / 2 = offC g o by
      simp only [offC, offA, List.length_append]; omega] at this
  have hszv : szOf x ar g = 6 + lw2 (cntW g.lw) + (lw2 (cntW g.aw) + lw2 (cntW g.cw) +
      (if hasTab x ar then (nFld g + 5) / 2 else 0)) := by unfold szOf; rw [ite_eq_left hk]
  have hoA : offA g o = o + 6 + lw2 (cntW g.lw) := by unfold offA; rw [e1]; omega
  have hoC : offC g o = offA g o + lw2 (cntW g.aw) := by unfold offC; rw [ea]; omega
  have hca := cntW_of_lps hLa
  have hcc := cntW_of_lps hLc
  have hV' := ind_word0 caps hV (sz := szOf x ar g) (by omega)
  rw [hca] at hszv hoC
  rw [hcc] at hszv
  simp only [lw2] at hszv hoA hoC
  unfold KindAt
  rw [h0, h3, h4]
  refine ⟨hV'.2.1, hV'.2.2.1, hV'.2.2.2.1, hV'.2.2.2.2, ?_, ?_, ?_, ?_⟩
  · rw [fld_def']; omega
  · rw [fld_def']; omega
  · rw [fld_pack_lo (by omega) (by omega)]
    exact listAt_of_seg hSa hLa (by unfold listWords; omega)
  · rw [fld_pack_hi (by omega) (by omega)]
    exact listAt_of_seg hSc hLc (by unfold listWords; omega)

theorem kind_ctor (x : CmE) (ar : Bool) (g : CmG) (o : Nat) (ws' : List (BitVec 64)) (cv : CValH) (nP nF : Nat)
    (T : Handle) (hDG : DescAtG x.b x.R x.W x.dw (.ctorInfo cv nP nF T)) (hsz : o + szOf x ar g < 2 ^ 32)
    (hH : SegW ws' o (hdrOut x ar g o (szOf x ar g))) :
    KindAt ws' (o + szOf x ar g) o (.ctorInfo cv nP nF T) := by
  obtain ⟨_, hV, _, _, _, hW3, hnp, hnf, hT⟩ := hDG
  have hW3' : (dwW x 3).toNat = nP + 2 ^ 32 * nF := hW3
  have hV' : (dwW x 0).toNat = 5 := by rw [show dwW x 0 = 5#64 from hV]; rfl
  have hk := kindB_ctor hV
  obtain ⟨h0, _, h2, h3, _, _⟩ := hdr_words hH
  rw [ite_eq_right (by omega)] at h2
  have hw1 : (dwW x 1).toNat < 2 ^ 64 := (dwW x 1).isLt
  unfold KindAt
  rw [h0, h2, h3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [fld_pack (Nat.mod_lt _ (by decide)) (by omega), hV']; omega
  · rw [fld_pack_hi (by omega) (Nat.mod_lt _ (by decide)), ← fld_lo32]; exact hT
  · rw [fld_def']; omega
  · rw [fld_def']; omega

theorem fireOut_join0 (g : CmG) : ∃ r, join32 (fireOut g) = g.fw.getD 0 0#64 :: r := by
  unfold fireOut
  rw [List.append_assoc, List.append_assoc, join32_append _ _ (by simp [halves]), join32_halves]
  exact ⟨_, rfl⟩

theorem fireOut_len_ge (g : CmG) (h1 : 2 + nLev g ≤ 2 * g.fw.length) : 2 + nLev g ≤ (fireOut g).length := by
  unfold fireOut
  simp only [List.length_append, halves, List.length_cons, List.length_nil, List.length_take, List.length_drop,
    length_halves]
  omega

theorem fireOut_lv (g : CmG) (h1 : 2 + nLev g ≤ 2 * g.fw.length) (i : Nat) (hi : i < nLev g) :
    (fireOut g).getD (2 * 1 + i) 0 = (halves g.fw).getD (2 * 1 + i) 0 := by
  unfold fireOut
  have hA : (halves [g.fw.getD 0 0#64]).length = 2 := rfl
  have hB : (((halves g.fw).drop 2).take (nLev g)).length = nLev g := by
    simp only [List.length_take, List.length_drop, length_halves]; omega
  rw [getD_app_left _ _ _ _ (by simp only [List.length_append, hA, hB]; omega),
    getD_app_left _ _ _ _ (by simp only [List.length_append, hA, hB]; omega),
    getD_app_right _ _ _ _ (by rw [hA]; omega), hA, getD_take _ _ _ _ (by omega), getD_drop,
    show 2 + (2 * 1 + i - 2) = 2 * 1 + i by omega]

theorem fireOut_pin (g : CmG) (hk : fireKind g = 1) (h1 : 2 + nLev g ≤ 2 * g.fw.length)
    (h2 : 2 + rnd2 (nLev g) + nPin g + 1 ≤ 2 * g.fw.length) (m : Nat) (hm : m ≤ nPin g) :
    (fireOut g).getD (2 + rnd2 (nLev g) + m) 0 = (halves g.fw).getD (2 + rnd2 (nLev g) + m) 0 := by
  unfold fireOut
  rw [ite_eq_left hk]
  have hA : (halves [g.fw.getD 0 0#64]).length = 2 := rfl
  have hB : (((halves g.fw).drop 2).take (nLev g)).length = nLev g := by
    simp only [List.length_take, List.length_drop, length_halves]; omega
  have hC : (if nLev g % 2 = 1 then [0#32] else []).length = nLev g % 2 := by
    split <;> simp only [List.length_cons, List.length_nil] <;> omega
  have hD : (((halves g.fw).drop (2 + rnd2 (nLev g))).take (nPin g + 1)).length = nPin g + 1 := by
    simp only [List.length_take, List.length_drop, length_halves]; simp only [rnd2] at h2 ⊢; omega
  rw [getD_app_right _ _ _ _ (by simp only [List.length_append, hA, hB, hC, rnd2]; omega)]
  rw [show 2 + rnd2 (nLev g) + m - (halves [g.fw.getD 0 0#64] ++ ((halves g.fw).drop 2).take (nLev g) ++
      (if nLev g % 2 = 1 then [0#32] else [])).length = m by
    simp only [List.length_append, hA, hB, hC, rnd2]; omega]
  rw [getD_app_left _ _ _ _ (by rw [hD]; omega), getD_take _ _ _ _ (by omega), getD_drop]

theorem fire_at (g : CmG) (ws' : List (BitVec 64)) (lim fo : Nat) (f : RecRuleFireH) (hFW : FireW g.fw f)
    (hfo : 0 < fo) (hSW : SegW ws' fo (join32 (fireOut g))) (hSF : Seg ws' fo (fireOut g))
    (hlim : fo + ((nLev g + 3) / 2 + (if fireKind g = 1 then lw2 (nPin g) else 0)) ≤ lim) :
    ConLecheX86.Prove.Env.FireAt ws' lim fo f := by
  obtain ⟨hb1, hb2⟩ := fire_facts g f hFW
  have hw0 : ws'.getD fo 0 = g.fw.getD 0 0#64 := by
    obtain ⟨r, hr⟩ := fireOut_join0 g
    have := hSW 0 (by rw [hr]; simp)
    rw [hr] at this; exact this
  have hflen := fireOut_len_ge g hb1
  have hlv : ∀ i, i < nLev g →
      ConLecheX86.Prove.Env.u32At ws' (fo + 1) i = ConLecheX86.Prove.Env.u32At g.fw 1 i := by
    intro i hi
    rw [u32At_shift, hSF _ (by omega), fireOut_lv g hb1 i hi, halves_e_u32At]
  cases f with
  | plain => exact hFW.elim
  | levels lvls =>
    obtain ⟨_, hk2, hL, hlvs⟩ := hFW
    have hnl : nLev g = lvls.length := by rw [nLev_eq]; exact hL
    have hfk : fireKind g = 2 := by rw [fireKind_eq]; exact hk2
    rw [hfk, ite_eq_right (by decide)] at hlim
    refine ⟨hfo, by omega, ?_, ?_, ?_⟩
    · rw [hw0]; exact hk2
    · rw [hw0]; exact hL
    · intro i hi; rw [hlv i (by omega)]; exact hlvs i hi
  | nested lvls pins =>
    obtain ⟨_, hk1, hL, hlvs, hP⟩ := hFW
    have hnl : nLev g = lvls.length := by rw [nLev_eq]; exact hL
    have hfk : fireKind g = 1 := by rw [fireKind_eq]; exact hk1
    have hnp : nPin g = pins.length := by rw [nPin_eq g _ hnl]; exact hP.2.1
    rw [ite_eq_left hfk] at hlim
    have hb2' := hb2 hfk
    have hfl := fireOut_length g hb1 hb2
    rw [ite_eq_left hfk] at hfl
    refine ⟨hfo, by omega, ?_, ?_, ?_, ?_⟩
    · rw [hw0]; exact hk1
    · rw [hw0]; exact hL
    · intro i hi; rw [hlv i (by omega)]; exact hlvs i hi
    · have hpin : ∀ m, m ≤ nPin g → ConLecheX86.Prove.Env.u32At ws' (fo + 1 + (lvls.length + 1) / 2) m =
          ConLecheX86.Prove.Env.u32At g.fw (1 + (lvls.length + 1) / 2) m := by
        intro m hm
        rw [Nat.add_assoc, u32At_shift, hSF _ (by simp only [lw2] at hfl; omega), ← halves_e_u32At]
        congr 1
        rw [show 2 * (1 + (lvls.length + 1) / 2) + m = 2 + rnd2 (nLev g) + m by simp only [rnd2]; omega]
        exact fireOut_pin g hfk hb1 hb2' m hm
      refine ⟨by unfold listWords; simp only [lw2] at hlim; omega, ?_, ?_⟩
      · rw [hpin 0 (by omega)]; exact hP.2.1
      · intro i hi; rw [hpin (i + 1) (by omega)]; exact hP.2.2 i hi

theorem kind_rec (x : CmE) (ar : Bool) (g : CmG) (o : Nat) (ws' : List (BitVec 64)) (cv : CValH) (mI rP : Nat)
    (isK : Bool) (rules : List RecRuleH)
    (hDG : DescAtG x.b x.R x.W x.dw (.recInfo cv mI rP isK rules)) (hL1 : LpsAt cv.lps g.lw)
    (hR : 0 < rules.length → RulesW g.rw rules)
    (hF : dwW x 6 ≠ 0#64 → FireW g.fw x.fv ∧ ∀ rl ∈ rules, rl.fire = x.fv)
    (hsz : o + szOf x ar g < 2 ^ 32)
    (hH : SegW ws' o (hdrOut x ar g o (szOf x ar g)))
    (hS : Seg ws' (o + 6) (tailOut x ar g o)) (hW : SegW ws' (o + 6) (join32 (tailOut x ar g o))) :
    KindAt ws' (o + szOf x ar g) o (.recInfo cv mI rP isK rules) := by
  obtain ⟨_, hV, _, _, _, hW3, hmI, hrP, hn, _, hfire⟩ := hDG
  have hW3' : (dwW x 3).toNat = mI + 2 ^ 32 * rP := hW3
  have hk := kindB_rec hV
  have hk4 : ¬ kindB x = 4 := by omega
  obtain ⟨h0, _, _, h3, h4, _⟩ := hdr_words hH
  rw [ite_eq_right hk4, ite_eq_left hk] at h4
  unfold tailOut at hS hW
  rw [ite_eq_right hk4, ite_eq_left hk, List.append_assoc] at hS hW
  have hb1 := lps_bound hL1
  have e1 := listOut_length _ hb1
  have hnr : nRul x = rules.length := by unfold nRul; rw [← hn, fld_lo32]
  have hszv : szOf x ar g = 6 + lw2 (cntW g.lw) + (2 * nRul x + (if hasFire x then
      (nLev g + 3) / 2 + (if fireKind g = 1 then lw2 (nPin g) else 0) else 0)) := by
    unfold szOf; rw [ite_eq_right hk4, ite_eq_left hk]
  have hoA : offA g o = o + 6 + lw2 (cntW g.lw) := by unfold offA; rw [e1]; omega
  have hSW1 : SegW ws' (offA g o)
      (join32 (rulesOut g (nRul x) (fireOff x g o) ++ (if hasFire x then fireOut g else []))) :=
    SegJ.right hW (by rw [e1]; omega)
  have hRL : SegW ws' (offA g o) ((List.range (nRul x)).flatMap fun i =>
      [g.rw.getD (2 * i) 0#64, pack ((g.rw.getD (2 * i + 1) 0#64).toNat % 2 ^ 32) (fireOff x g o)]) := by
    have := SegJ.left hSW1 (by rw [rulesOut_length]; omega)
    unfold rulesOut at this; rwa [join32_halves] at this
  have hFseg : hasFire x = true → SegW ws' (offA g o + 2 * nRul x) (join32 (fireOut g)) ∧
      Seg ws' (offA g o + 2 * nRul x) (fireOut g) := by
    intro hFi
    have h1 := SegJ.right hSW1 (by rw [rulesOut_length]; omega)
    have h2 := (hS.right (by rw [e1]; omega)).right (by rw [rulesOut_length]; omega)
    rw [rulesOut_length] at h1 h2
    simp only [hFi, ↓reduceIte] at h1 h2
    rw [show 4 * nRul x / 2 = 2 * nRul x by omega] at h1 h2
    exact ⟨h1, h2⟩
  have hfo_lt : fireOff x g o < 2 ^ 32 := by unfold fireOff; split <;> omega
  have hoA_lt : offA g o < 2 ^ 32 := by omega
  have hnr_lt : nRul x < 2 ^ 32 := by unfold nRul; exact Nat.mod_lt _ (by decide)
  have hV' := rec_word0 isK hV (sz := szOf x ar g) (by omega)
  unfold KindAt
  rw [h0, h3, h4]
  refine ⟨hV'.1, hV'.2, ?_, ?_, ?_, ?_⟩
  · rw [fld_def']; omega
  · rw [fld_def']; omega
  · rw [fld_pack_lo hnr_lt hoA_lt, hnr]
  · intro i hi
    rw [fld_pack_hi hnr_lt hoA_lt]
    have hrw := (hR (by omega)).2 i hi
    obtain ⟨hw0', hw1'⟩ := fm2_getD (fun i => g.rw.getD (2 * i) 0#64)
      (fun i => pack ((g.rw.getD (2 * i + 1) 0#64).toNat % 2 ^ 32) (fireOff x g o)) (nRul x) i (by omega)
    have hr0 : ws'.getD (offA g o + 2 * i) 0 = g.rw.getD (2 * i) 0#64 := by
      rw [hRL (2 * i) (by rw [fm2_length]; omega)]; exact hw0'
    have hr1 : ws'.getD (offA g o + 2 * i + 1) 0 =
        pack ((g.rw.getD (2 * i + 1) 0#64).toNat % 2 ^ 32) (fireOff x g o) := by
      rw [Nat.add_assoc, hRL (2 * i + 1) (by rw [fm2_length]; omega)]; exact hw1'
    have hrlt := Nat.mod_lt (g.rw.getD (2 * i + 1) 0#64).toNat (show 0 < 2 ^ 32 by decide)
    unfold RuleAt
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have : 2 * nRul x ≤ szOf x ar g - 6 - lw2 (cntW g.lw) := by rw [hszv]; omega
      omega
    · rw [hr0]; exact hrw.1
    · rw [hr0]; exact hrw.2.1
    · rw [hr1, fld_pack_lo hrlt hfo_lt, ← fld_lo32]; exact hrw.2.2
    · rw [hr1, fld_pack_hi hrlt hfo_lt]
      cases hFi : hasFire x
      · have h6 : dwW x 6 = 0#64 := by
          refine Decidable.byContradiction fun h => ?_
          have := (hasFire_iff x).2 h
          rw [hFi] at this; exact Bool.false_ne_true this
        have hfo : fireOff x g o = 0 := by unfold fireOff; rw [hFi]; rfl
        rw [hfo]
        rcases hfire with ⟨_, hpl⟩ | ⟨f, hne, _, _⟩
        · rw [hpl _ (List.getElem_mem hi)]; rfl
        · exact absurd h6 hne
      · obtain ⟨hFW, hall⟩ := hF ((hasFire_iff x).1 hFi)
        rw [hall _ (List.getElem_mem hi)]
        have hfo : fireOff x g o = offA g o + 2 * nRul x := by unfold fireOff; rw [hFi]; rfl
        rw [hfo]
        obtain ⟨hFW1, hFS1⟩ := hFseg hFi
        refine fire_at g ws' (o + szOf x ar g) (offA g o + 2 * nRul x) x.fv hFW (by omega) hFW1 hFS1 ?_
        simp only [hFi, ↓reduceIte] at hszv
        omega

/-! ## The table -/

theorem tabOut_join (g : CmG) :
    ∃ r, join32 (tabOut g) = g.tw.getD 0 0#64 :: ((g.tw.getD 1 0#64).setWidth 32).setWidth 64 :: r := by
  unfold tabOut
  rw [List.append_assoc, join32_append _ _ (by simp [halves]), join32_halves]
  exact ⟨_, rfl⟩

theorem tabOut_body (g : CmG) (h : 4 + nFld g ≤ 2 * g.tw.length) (i : Nat) (hi : i < nFld g) :
    (tabOut g).getD (2 * 2 + i) 0 = (halves g.tw).getD (2 * 2 + i) 0 := by
  unfold tabOut
  have hA : (halves [g.tw.getD 0 0#64, ((g.tw.getD 1 0#64).setWidth 32).setWidth 64]).length = 4 := rfl
  have hB : (((halves g.tw).drop 4).take (nFld g)).length = nFld g := by
    simp only [List.length_take, List.length_drop, length_halves]; omega
  rw [getD_app_left _ _ _ _ (by simp only [List.length_append, hA, hB]; omega),
    getD_app_right _ _ _ _ (by rw [hA]; omega), hA, getD_take _ _ _ _ (by omega), getD_drop,
    show 4 + (2 * 2 + i - 4) = 2 * 2 + i by omega]

theorem tab_ok (x : CmE) (ar : Bool) (g : CmG) (o : Nat) (ws' : List (BitVec 64)) (cv : CValH) (caps : IndCapsH)
    (t : ProjTableH) (hDG : DescAtG x.b x.R x.W x.dw (.indInfo cv caps)) (hT : hasTab x ar = true)
    (hTW : TabW g.tw (.indInfo cv caps) t)
    (hL1 : LpsAt cv.lps g.lw) (hLa : LpsAt caps.all g.aw) (hLc : LpsAt caps.ctors g.cw)
    (hsz : o + szOf x ar g < 2 ^ 32)
    (hH : SegW ws' o (hdrOut x ar g o (szOf x ar g)))
    (hS : Seg ws' (o + 6) (tailOut x ar g o)) (hW : SegW ws' (o + 6) (join32 (tailOut x ar g o))) :
    kindOf ws' o = 4 ∧ o < c5Of ws' o ∧ c5Of ws' o + tableWords t.numFields ≤ o + szOf x ar g ∧
      fld (ws'.getD (c5Of ws' o) 0#64) 32 32 = t.numFields ∧ tableAt ws' (c5Of ws' o) (.indInfo cv caps) = t := by
  obtain ⟨_, hV, _⟩ := hDG
  have hk : kindB x = 4 := kindB_ind hV
  obtain ⟨h0, _, _, _, _, h5⟩ := hdr_words hH
  rw [ite_eq_left hT] at h5
  obtain ⟨htl, hct, hnf, hnp, hbs, hbd, hsn, hlp⟩ := hTW
  have hnf' : nFld g = t.numFields := by rw [nFld_eq]; exact hnf
  have htb : 4 + nFld g ≤ 2 * g.tw.length := by rw [hnf', htl]; unfold tableWords; omega
  unfold tailOut at hS hW
  rw [ite_eq_left hk, ite_eq_left hT] at hS hW
  have hb1 := lps_bound hL1
  have hba := lps_bound hLa
  have hbc := lps_bound hLc
  have e1 := listOut_length _ hb1
  have ea := listOut_length _ hba
  have ec := listOut_length _ hbc
  have hszv : szOf x ar g = 6 + lw2 (cntW g.lw) + (lw2 (cntW g.aw) + lw2 (cntW g.cw) + (nFld g + 5) / 2) := by
    unfold szOf; rw [ite_eq_left hk, ite_eq_left hT]
  have hoT : offT g o = o + 6 + lw2 (cntW g.lw) + lw2 (cntW g.aw) + lw2 (cntW g.cw) := by
    unfold offT offC offA; rw [e1, ea, ec]; omega
  have hc5 : c5Of ws' o = offT g o := by
    unfold c5Of; rw [h5, fld_ofNat (by omega)]; omega
  have hlen3 : (listOut g.lw ++ listOut g.aw ++ listOut g.cw).length % 2 = 0 := by
    simp only [List.length_append]; omega
  have hoff : o + 6 + (listOut g.lw ++ listOut g.aw ++ listOut g.cw).length / 2 = offT g o := by
    simp only [List.length_append]; omega
  have hTW' : SegW ws' (offT g o) (join32 (tabOut g)) := by
    have := SegJ.right hW hlen3; rwa [hoff] at this
  have hTS : Seg ws' (offT g o) (tabOut g) := by
    have := Seg.right hS hlen3; rwa [hoff] at this
  obtain ⟨r, hr⟩ := tabOut_join g
  have hw0 : ws'.getD (offT g o) 0 = g.tw.getD 0 0#64 := by
    have := hTW' 0 (by rw [hr]; simp); rw [hr] at this; exact this
  have hw1 : ws'.getD (offT g o + 1) 0 = ((g.tw.getD 1 0#64).setWidth 32).setWidth 64 := by
    have := hTW' 1 (by rw [hr]; simp); rw [hr] at this; exact this
  have hlenT := tabOut_length g htb
  rw [hc5]
  refine ⟨?_, by omega, ?_, ?_, ?_⟩
  · unfold kindOf; rw [h0]; exact (ind_word0 caps hV (by omega)).2.1
  · rw [hoT]; unfold tableWords; rw [← hnf']; omega
  · show fld (ws'.getD (offT g o) 0) 32 32 = _
    rw [hw0]; exact hnf
  · obtain ⟨sn, lp, np, ct, nf, bd⟩ := t
    simp only at hct hnf hnp hbs hbd hsn hlp hnf' ⊢
    unfold tableAt
    simp only [ProjTableH.mk.injEq]
    refine ⟨hsn.symm, hlp.symm, ?_, ?_, ?_, ?_⟩
    · rw [hw1, fld_lo32, BitVec.toNat_setWidth, BitVec.toNat_setWidth, ← hnp, fld_lo32]; omega
    · rw [hw0]; exact hct
    · rw [hw0]; exact hnf
    · apply Array.ext
      · rw [Array.size_ofFn, hw0, hbs]; exact hnf
      · intro i h1 h2
        rw [Array.getElem_ofFn]
        show ConLecheX86.Prove.Env.u32At ws' (offT g o + 2) i = _
        rw [u32At_shift, hTS _ (by omega), tabOut_body g htb i (by omega), halves_e_u32At]
        exact hbd i h2

end CrecDecode

open CrecDecode in
theorem made_of_spec' (x : CmE) (ar : Bool) (g : CmG) (hD : DescAtA ar x.b x.R x.W x.dw x.tb x.fv x.c)
    (hG : GOK x g)
    (ws : List (BitVec 64)) (o : Nat) (hroom : o + szOf x ar g ≤ ws.length) (hcap : ws.length < 2 ^ 32) :
    CrecMadeW ws (crecImg x ar g ws o) o (szOf x ar g) x.c x.tb := by
  have hb := bounds_of x ar g hD hG
  have hlen := tailOut_length' x ar g o hb
  have h6 : 6 ≤ szOf x ar g := by have := szOf_ge x ar g; omega
  have hsz : o + szOf x ar g < 2 ^ 32 := by omega
  have hHl : (hdrOut x ar g o (szOf x ar g)).length = 6 := rfl
  obtain ⟨hL, hAg, hUp⟩ := img_frame ws _ _ o _ hHl hlen h6 hroom
  obtain ⟨hH, hW, hS⟩ := img_parts (ws.take o) (hdrOut x ar g o (szOf x ar g)) (ws.drop (o + szOf x ar g))
    (tailOut x ar g o) o (by rw [List.length_take]; omega) hHl (by omega)
  unfold crecImg
  generalize ws.take o ++ hdrOut x ar g o (szOf x ar g) ++ join32 (tailOut x ar g o) ++
    ws.drop (o + szOf x ar g) = ws' at hL hAg hUp hH hW hS ⊢
  have hDG := descA_G hD
  refine ⟨hL, hroom, hAg, hUp, ?_, ?_, ?_⟩
  · unfold crecSize; rw [(hdr_words hH).1, fld_pack_hi (Nat.mod_lt _ (by decide)) (by omega)]
  · unfold GOK at hG
    rcases hc : x.c with cv | cv | cv | ⟨cv, caps⟩ | ⟨cv, nP, nF, T⟩ | ⟨cv, mI, rP, isK, rules⟩
    · rw [hc] at hDG; exact hDG.elim
    · rw [hc] at hDG; exact hDG.elim
    · rw [hc] at hDG; exact hDG.elim
    · rw [hc] at hDG hG
      obtain ⟨hL1, hLa, hLc, _⟩ := hG
      exact crec_of x ar g o ws' _ hDG.2.2.1 hDG.2.2.2.1 hL1 hsz hH hS
        (kind_ind x ar g o ws' cv caps hDG hL1 hLa hLc hsz hH hS)
    · rw [hc] at hDG hG
      exact crec_of x ar g o ws' _ hDG.2.2.1 hDG.2.2.2.1 hG.1 hsz hH hS
        (kind_ctor x ar g o ws' cv nP nF T hDG hsz hH)
    · rw [hc] at hDG hG
      obtain ⟨hL1, hR, hF⟩ := hG
      exact crec_of x ar g o ws' _ hDG.2.2.1 hDG.2.2.2.1 hL1 hsz hH hS
        (kind_rec x ar g o ws' cv mI rP isK rules hDG hL1 hR hF hsz hH hS hW)
  · rcases htb : x.tb with _ | t
    · rw [htb] at hD
      have hT := tab_none hD
      show c5Of ws' o = 0
      unfold c5Of; rw [(hdr_words hH).2.2.2.2.2, hT]; exact fld_zero 0 32
    · rw [htb] at hD
      obtain ⟨har, ⟨cv, caps, hc⟩, h6'⟩ := tab_some hD
      rw [hc] at hDG
      have hk := kindB_ind hDG.2.1
      have hT : hasTab x ar = true := (hasTab_iff x ar).2 ⟨hk, har, h6'⟩
      unfold GOK at hG; rw [hc] at hG
      obtain ⟨hL1, hLa, hLc, htw⟩ := hG
      rw [htb] at htw
      show kindOf ws' o = 4 ∧ o < c5Of ws' o ∧ c5Of ws' o + tableWords t.numFields ≤ o + szOf x ar g ∧
        fld (ws'.getD (c5Of ws' o) 0#64) 32 32 = t.numFields ∧ tableAt ws' (c5Of ws' o) x.c = t
      rw [hc]
      exact tab_ok x ar g o ws' cv caps t hDG hT htw hL1 hLa hLc hsz hH hS hW

end ConLecheX86.Prove.F11.Blk
