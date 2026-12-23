import ConLecheX86.FlushCone.Cap16.PromoteRecFireStmt
import ConLecheX86.FlushCone.Cap16.PromoteRecView
import ConLecheX86.FlushCone.Cap16.PartTopValue

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom EnvRep EnvAcc CRecOK crecSize kindOf KindAt u32At)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.Prove.Cap16.RecRegion118

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top ConLecheX86.Prove.Cap16.EnvFrame
open ConLecheX86.Prove.Cap16.RecInv ConLecheX86.Prove.Cap16.RecMem

variable [X86WP.XHost]

/-! ## The record is a REC -/

omit [X86WP.XHost] in
/-- **A record whose kind byte is 6 is a recursor in the view.** -/
theorem rec_kind {ws : List (BitVec 64)} {lim o : Nat} {ρ : Handle → Handle} {c : CInfoH}
    (hk6 : kindOf ws o = 6) (hk : KindAt ws lim o (mapCv ρ c)) :
    ∃ (v : CValH) (mI rP : Nat) (isK : Bool) (rs : List RecRuleH), c = .recInfo v mI rP isK rs := by
  unfold kindOf at hk6
  cases c with
  | axiomInfo v => simp only [mapCv, KindAt] at hk; omega
  | defnInfo v x h => simp only [mapCv, KindAt] at hk; have := hk.1; omega
  | thmInfo v => simp only [mapCv, KindAt] at hk; omega
  | indInfo v caps => simp only [mapCv, KindAt] at hk; have := hk.1; omega
  | ctorInfo v nP nF T => simp only [mapCv, KindAt] at hk; have := hk.1; omega
  | recInfo v mI rP isK rs => exact ⟨v, mI, rP, isK, rs, rfl⟩

/-! ## The header word, as two halves -/

omit [X86WP.XHost] in
theorem half_lo (ws : List (BitVec 64)) (q : Nat) :
    fld (ws.getD q 0) 0 32 = ((halves ws).getD (2 * q) 0).toNat := by
  rw [getD_halves ws q, ConLecheX86.Prove.Cap16.TopValue.fld_lo]

omit [X86WP.XHost] in
theorem half_hi (ws : List (BitVec 64)) (q : Nat) :
    fld (ws.getD q 0) 32 32 = ((halves ws).getD (2 * q + 1) 0).toNat := by
  rw [getD_halves ws q, ConLecheX86.Prove.Cap16.TopValue.fld_hi]

/-! ## The bounds -/

/-- What the arm's invariant says of the REC at `gh.i`, in the words the region uses. -/
structure RecFacts (ws : List (BitVec 64)) (o n : Nat) : Prop where
  size6 : 6 ≤ crecSize ws o
  fits : o + crecSize ws o ≤ ws.length
  len : nOf ws o = n
  rules : 0 < n → o + 6 ≤ pOf ws o ∧ pOf ws o + 2 * n ≤ o + crecSize ws o
  walk : FireWalked ws o → InTile ws o (fireExtent ws o).1 (fireExtent ws o).2
  pend : pOf ws o ≠ 0 → pOf ws o ≤ o + crecSize ws o

/-- The fire record by position starts at `p + 2 n`. -/
theorem fireBase_eq (ws : List (BitVec 64)) (o : Nat) : fireBase ws o = pOf ws o + 2 * nOf ws o := rfl

theorem walk_tile {ws : List (BitVec 64)} {o n : Nat} (hf : RecFacts ws o n) (hwk : FireWalked ws o) :
    o + 6 ≤ fireBase ws o ∧
      fireBase ws o + (fireExtent ws o).2 ≤ o + crecSize ws o ∧ 1 ≤ (fireExtent ws o).2 := by
  have hin := hf.walk hwk
  have hp : pOf ws o ≠ 0 := hwk.1
  have hfb : fireBase ws o ≠ 0 := by rw [fireBase_eq]; omega
  have hpos := fireExtent_pos ws o
  have he1 : (fireExtent ws o).1 = fireBase ws o := rfl
  unfold InTile at hin
  rw [he1] at hin
  omega

/-- **The rules of a walked record start past the header.** -/
theorem walk_p6 {ws : List (BitVec 64)} {o n : Nat} (hf : RecFacts ws o n) (hwk : FireWalked ws o) :
    o + 6 ≤ pOf ws o := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · have h := (walk_tile hf hwk).1
    rw [fireBase_eq, hf.len, h0] at h
    omega
  · exact (hf.rules hpos).1

/-- **The halves of the walked record**: the rules and the fire record with its pad fit in ENV. -/
theorem walk_len {ws : List (BitVec 64)} {o n : Nat} (hf : RecFacts ws o n) (hwk : FireWalked ws o) :
    2 * pOf ws o + 4 * nOf ws o + 2 ≤ 2 * ws.length ∧
      2 * pOf ws o + recLen ws (pOf ws o) (nOf ws o) ≤ 2 * ws.length := by
  obtain ⟨t1, t2, t3⟩ := walk_tile hf hwk
  have hfits := hf.fits
  have hfb := fireBase_eq ws o
  have hfp : firePin ws o = fireBase ws o + 1 + (fireLv ws o + 1) / 2 := rfl
  have hA : 2 * fireBase ws o + 2 ≤ (halves ws).length := by rw [length_halves]; omega
  have hlev : fireLev ws (fireBase ws o) = fireLv ws o := by
    simp only [fireLev, u32At, fireLv, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.add_zero]
  have hpin : firePinW ws (fireBase ws o) = firePin ws o := by
    simp only [firePinW, firePin, hlev]
  have hrl : recLen ws (pOf ws o) (nOf ws o) = 4 * nOf ws o + (fireAt ws (fireBase ws o)).2.2 := rfl
  refine ⟨by omega, ?_⟩
  by_cases h1 : fireKind ws o = 1
  · have hx := fireAt_ext_one ws (fireBase ws o) hA h1
    rw [hlev, hpin] at hx
    have he := fireExtent_one h1
    unfold padLen at hx
    rw [hrl, hx]; omega
  · by_cases h2 : fireKind ws o = 2
    · have hx := fireAt_ext_two ws (fireBase ws o) hA h2
      rw [hlev] at hx
      have he := fireExtent_two h2
      unfold padLen at hx
      rw [hrl, hx]; omega
    · have hx := fireAt_ext_other ws (fireBase ws o) hA h1 h2
      rw [hrl, hx]; omega

/-- **The rules alone fit in ENV** (some rules, not walked or walked). -/
theorem rules_len {ws : List (BitVec 64)} {o n : Nat} (hf : RecFacts ws o n) (hpos : 0 < n) :
    2 * pOf ws o + 4 * nOf ws o ≤ 2 * ws.length ∧ 2 * (o + 4) + 2 ≤ 2 * pOf ws o := by
  obtain ⟨r1, r2⟩ := hf.rules hpos
  have := hf.fits
  have := hf.len
  omega

/-! ## The guard -/

omit [X86WP.XHost] in
/-- An unsigned compare of two offsets from one base, neither of which wraps. -/
theorem ult_off (eb : BitVec 64) (a b : Nat) (hb : eb.toNat + b < 2 ^ 64) (hab : a ≤ b) :
    ((eb + BitVec.ofNat 64 a).ult (eb + BitVec.ofNat 64 b) = true) ↔ a < b := by
  have ha' : (eb + BitVec.ofNat 64 a).toNat = eb.toNat + a := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hb' : (eb + BitVec.ofNat 64 b).toNat = eb.toNat + b := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [BitVec.ult, ha', hb', decide_eq_true_iff]
  omega

theorem hasFire_iff {ws : List (BitVec 64)} {o n : Nat} (eb : BitVec 64) (hf : RecFacts ws o n)
    (hfit : eb.toNat + 8 * (o + crecSize ws o) < 2 ^ 64) (hp : pOf ws o ≠ 0)
    (hpe : pOf ws o ≤ o + crecSize ws o) :
    ((eb + BitVec.ofNat 64 (8 * pOf ws o + 16 * n)).ult
        (eb + BitVec.ofNat 64 (8 * (o + crecSize ws o))) = true) ↔ FireWalked ws o := by
  have hl := hf.len
  by_cases hwk : FireWalked ws o
  · have h1 := hwk.2
    rw [fireBase_eq] at h1
    refine ⟨fun _ => hwk, fun _ => ?_⟩
    rw [ult_off eb _ _ (by omega) (by omega)]
    omega
  · have hle : pOf ws o + 2 * n ≤ o + crecSize ws o := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · rw [h0]; omega
      · exact (hf.rules hpos).2
    have hge : o + crecSize ws o ≤ pOf ws o + 2 * n := by
      have : ¬ (pOf ws o + 2 * nOf ws o < o + crecSize ws o) := fun h => hwk ⟨hp, by rw [fireBase_eq]; exact h⟩
      omega
    refine ⟨fun h => ?_, fun h => absurd h hwk⟩
    rw [ult_off eb _ _ (by omega) (by omega)] at h
    omega

theorem top_of_some {st : Store} (hwf : st.WF) {h : Handle} (hs : (st.node? h).isSome) : h < st.top := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨ent, hent, -⟩ := ConLecheX86.Prove.Store.node?_eq_some hv
  exact ConLecheX86.Prove.Store.lt_top_of_nodes hwf hent

omit [X86WP.XHost] in
theorem mem_getD {l : List (BitVec 32)} {y : BitVec 32} (h : y ∈ l) : ∃ i, i < l.length ∧ l.getD i 0 = y := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact ⟨i, hi, by simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]⟩

theorem fire_live {ws : List (BitVec 64)} {o sb : Nat} {src : Store} (hwf : src.WF)
    (hfl : FireLive ws sb src o) (hk6 : kindOf ws o = 6) (hwk : FireWalked ws o)
    (h2 : 2 * fireBase ws o + 2 ≤ 2 * ws.length) :
    ∀ u ∈ (fireAt ws (fireBase ws o)).1.hs, sb ≤ u → u < src.top ∧ (src.node? u).isSome := by
  obtain ⟨hlv, hpn⟩ := hfl hk6 hwk
  have hL : 2 ≤ ((halves ws).drop (2 * fireBase ws o)).length := by
    rw [List.length_drop, length_halves]; omega
  have hfa : fireAt ws (fireBase ws o) = fireFrom (((halves ws).drop (2 * fireBase ws o)).getD 0 0 ::
      ((halves ws).drop (2 * fireBase ws o)).getD 1 0 :: ((halves ws).drop (2 * fireBase ws o)).drop 2) :=
    fireFrom_cons _ hL
  have hk0 : (((halves ws).drop (2 * fireBase ws o)).getD 0 0).toNat % 256 =
      fld (ws.getD (fireBase ws o) 0) 0 8 := by
    rw [getD_drop', Nat.add_zero, toNat_half_lo, kind_byte]
  have hb : (((halves ws).drop (2 * fireBase ws o)).getD 1 0).toNat = fireLv ws o := by
    rw [getD_drop', toNat_half_hi]; rfl
  have hr : ∀ k, (((halves ws).drop (2 * fireBase ws o)).drop 2).getD k 0 =
      (halves ws).getD (2 * fireBase ws o + 2 + k) 0 := by
    intro k; rw [getD_drop', getD_drop']; congr 1; omega
  rw [hfa]
  intro u hu hsb
  have hlevel : ∀ y ∈ (((halves ws).drop (2 * fireBase ws o)).drop 2).take (fireLv ws o),
      (fld (ws.getD (fireBase ws o) 0) 0 8 = 1 ∨ fld (ws.getD (fireBase ws o) 0) 0 8 = 2) →
      sb ≤ y.toNat → y.toNat < src.top ∧ (src.node? y.toNat).isSome := by
    intro y hy hk hs
    obtain ⟨i, hi, hiy⟩ := mem_getD hy
    have hi' : i < fireLv ws o := by rw [List.length_take] at hi; omega
    rw [getD_take_lt _ _ _ hi', hr] at hiy
    have e : y.toNat = u32At ws (fireBase ws o + 1) i := by
      rw [← hiy, show 2 * fireBase ws o + 2 + i = 2 * (fireBase ws o + 1) + i by omega, toNat_half_u32At]
    rw [e] at hs ⊢
    exact hlv hk i hi' hs
  have hpin : ∀ y ∈ ((((halves ws).drop (2 * fireBase ws o)).drop 2).drop
        (fireLv ws o + padLen (fireLv ws o) + 1)).take
        ((((halves ws).drop (2 * fireBase ws o)).drop 2).getD (fireLv ws o + padLen (fireLv ws o)) 0).toNat,
      fld (ws.getD (fireBase ws o) 0) 0 8 = 1 →
      sb ≤ y.toNat → y.toNat < src.top ∧ (src.node? y.toNat).isSome := by
    intro y hy hk hs
    obtain ⟨i, hi, hiy⟩ := mem_getD hy
    have hpl : fireLv ws o + padLen (fireLv ws o) = 2 * ((fireLv ws o + 1) / 2) := by unfold padLen; omega
    have hcnt : ((((halves ws).drop (2 * fireBase ws o)).drop 2).getD
        (fireLv ws o + padLen (fireLv ws o)) 0).toNat = u32At ws (firePin ws o) 0 := by
      rw [hr, hpl, show 2 * fireBase ws o + 2 + 2 * ((fireLv ws o + 1) / 2) = 2 * firePin ws o + 0 by
        unfold firePin; omega, toNat_half_u32At]
    rw [hcnt] at hi hiy
    have hi' : i < u32At ws (firePin ws o) 0 := by rw [List.length_take] at hi; omega
    rw [getD_take_lt _ _ _ hi', getD_drop', hr] at hiy
    have e : y.toNat = u32At ws (firePin ws o) (i + 1) := by
      rw [← hiy, show 2 * fireBase ws o + 2 + (fireLv ws o + padLen (fireLv ws o) + 1 + i) =
        2 * firePin ws o + (i + 1) by unfold firePin; omega, toNat_half_u32At]
    rw [e] at hs ⊢
    exact hpn hk i hi' hs
  by_cases h1 : fld (ws.getD (fireBase ws o) 0) 0 8 = 1
  · rw [fireFrom_one _ (by rw [hk0]; exact h1)] at hu
    simp only [fireFromOne, Fire.hs] at hu
    simp only [hk0, hb] at hu
    simp only [if_pos h1] at hu
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hu
    rcases List.mem_append.mp hy with hy | hy
    · exact hlevel y hy (Or.inl h1) hsb
    · exact hpin y hy h1 hsb
  · by_cases h2' : fld (ws.getD (fireBase ws o) 0) 0 8 = 2
    · rw [fireFrom_two _ (by rw [hk0]; exact h2')] at hu
      simp only [fireFromTwo, Fire.hs] at hu
      simp only [hk0, hb] at hu
      simp only [if_neg h1, if_pos h2'] at hu
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hu
      exact hlevel y hy (Or.inr h2') hsb
    · rw [fireFrom_other _ (by rw [hk0]; exact h1) (by rw [hk0]; exact h2')] at hu
      simp only [Fire.hs] at hu
      simp only [hk0] at hu
      simp only [if_neg h1, if_neg h2'] at hu
      simp at hu

end ConLecheX86.Prove.Cap16.RecRegion118
