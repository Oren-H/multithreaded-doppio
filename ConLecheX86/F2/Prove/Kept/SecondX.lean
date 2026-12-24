import ConLecheX86.F2.Prove.Kept.SecondImg

open Kraken.X64

namespace ConLecheX86.F2.Prove.Kept.SecondX

open ConLecheX86.Prove.Kept
open ConLecheX86.Model.FormSets (Sets Four count at' setOf look put one)

variable {t : X2Img} {m : Sets} {h v : Nat}

theorem places_count : 4 * count = 2 ^ x2Lg := by decide

theorem lo32_zero : lo32 0#64 = 0 := by decide

theorem placeOf_zero : placeOf 0#64 = none := by simp [placeOf]

def KeyOK (w : BitVec 64) : Prop := w ≠ 0#64 → lo32 w ≠ 0 ∧ hi32 w ≠ 0

theorem one_or {w : BitVec 64} (h0 : h ≠ 0) (o : Option Nat) : ((one (placeOf w) h).or o).getD 0 = if lo32 w = h then hi32 w else o.getD 0 := by
  by_cases hw : w = 0#64
  · subst hw
    rw [placeOf_zero, lo32_zero, ite_eq_right (fun e => h0 e.symm)]; rfl
  · have e : placeOf w = some (lo32 w, hi32 w) := ite_eq_right hw
    rw [e]
    by_cases hl : lo32 w = h
    · rw [ite_eq_left hl]; simp [one, hl]
    · rw [ite_eq_right hl]; simp [one, hl]

theorem one_zero {w : BitVec 64} (hk : KeyOK w) : one (placeOf w) 0 = none := by
  by_cases hw : w = 0#64
  · subst hw; rw [placeOf_zero]; rfl
  · have e : placeOf w = some (lo32 w, hi32 w) := ite_eq_right hw
    rw [e]; simp [one, (hk hw).1]

theorem lo_zero {w : BitVec 64} (hk : KeyOK w) (o : Nat) : (if lo32 w = 0 then hi32 w else o) = if w = 0#64 then 0 else o := by
  by_cases hw : w = 0#64
  · subst hw; rfl
  · rw [ite_eq_right (hk hw).1, ite_eq_right hw]

theorem four_answer {w0 w1 w2 w3 : BitVec 64} (k0 : KeyOK w0) (k1 : KeyOK w1) (k2 : KeyOK w2) (k3 : KeyOK w3) (h : Nat) :
    (Four.look ⟨placeOf w0, placeOf w1, placeOf w2, placeOf w3⟩ h).getD 0 =
      if lo32 w0 = h then hi32 w0 else if lo32 w1 = h then hi32 w1 else if lo32 w2 = h then hi32 w2 else if lo32 w3 = h then hi32 w3 else 0 := by
  unfold Four.look
  dsimp only
  by_cases h0 : h = 0
  · subst h0
    rw [one_zero k0, one_zero k1, one_zero k2, one_zero k3, lo_zero k3, lo_zero k2, lo_zero k1, lo_zero k0]
    repeat' split
    all_goals rfl
  · have e : one (placeOf w3) h = (one (placeOf w3) h).or none := Option.or_none.symm
    rw [e, one_or h0, one_or h0, one_or h0, one_or h0]
    rfl

theorem in_set {q j : Nat} (hq : q < count) (hj : j < 4) : 4 * q + j < 2 ^ x2Lg := by have := places_count; lia

theorem X2Core.answer (hr : X2Core t m) (h : Nat) : (look m h).getD 0 =
    if lo32 (t.ws.getD (4 * setOf h) 0#64) = h then hi32 (t.ws.getD (4 * setOf h) 0#64) else if lo32 (t.ws.getD (4 * setOf h + 1) 0#64) = h then hi32 (t.ws.getD (4 * setOf h + 1) 0#64)
      else if lo32 (t.ws.getD (4 * setOf h + 2) 0#64) = h then hi32 (t.ws.getD (4 * setOf h + 2) 0#64) else if lo32 (t.ws.getD (4 * setOf h + 3) 0#64) = h then hi32 (t.ws.getD (4 * setOf h + 3) 0#64)
      else 0 := by
  have hq := ConLecheX86.Model.FormSets.setOf_lt h
  unfold look
  rw [← hr.says _ hq]
  exact four_answer (hr.key _ (in_set (j := 0) hq (by decide))) (hr.key _ (in_set hq (by decide))) (hr.key _ (in_set hq (by decide))) (hr.key _ (in_set hq (by decide))) h

def placeW (h v : Nat) : BitVec 64 := BitVec.ofNat 64 (h + 2 ^ 32 * v)

theorem placeW_lo (hh : h < 2 ^ 32) : lo32 (placeW h v) = h := by
  unfold placeW lo32 X86WP.Heap.fld; rw [BitVec.toNat_ofNat]; lia

theorem placeW_hi (hh : h < 2 ^ 32) (hv : v < 2 ^ 32) : hi32 (placeW h v) = v := by
  unfold placeW hi32 X86WP.Heap.fld; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]; lia

theorem placeW_ne (h0 : 0 < h) (hh : h < 2 ^ 32) : placeW h v ≠ 0#64 := fun e => by
  have := placeW_lo (v := v) hh
  rw [e, lo32_zero] at this; lia

def pushW (ws : List (BitVec 64)) (p : Nat) (w : BitVec 64) : List (BitVec 64) :=
  ws.take p ++ (w :: ws.getD p 0#64 :: ws.getD (p + 1) 0#64 :: ws.getD (p + 2) 0#64 :: ws.drop (p + 4))

theorem pushW_len {ws : List (BitVec 64)} {p : Nat} {w : BitVec 64} (hp : p + 4 ≤ ws.length) : (pushW ws p w).length = ws.length := by
  unfold pushW; simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]; lia

theorem pushW_getD {ws : List (BitVec 64)} {p : Nat} {w : BitVec 64} (hp : p + 4 ≤ ws.length) (i : Nat) : (pushW ws p w).getD i 0#64 =
    if i < p then ws.getD i 0#64 else if i = p then w else if i < p + 4 then ws.getD (i - 1) 0#64 else ws.getD i 0#64 := by
  unfold pushW
  have hl : (ws.take p).length = p := by rw [List.length_take]; lia
  simp only [List.getD_eq_getElem?_getD]
  by_cases h1 : i < p
  · rw [ite_eq_left h1, List.getElem?_append_left (by lia), List.getElem?_take_of_lt h1]
  rw [ite_eq_right h1, List.getElem?_append_right (by lia), hl]
  by_cases h2 : i = p
  · rw [ite_eq_left h2, h2, Nat.sub_self]; rfl
  rw [ite_eq_right h2]
  by_cases h3 : i < p + 4
  · rw [ite_eq_left h3]
    obtain h | h | h : i = p + 1 ∨ i = p + 2 ∨ i = p + 3 := by lia
    all_goals
      subst h
      simp
  · rw [ite_eq_right h3]
    obtain ⟨j, rfl⟩ : ∃ j, i = p + 4 + j := ⟨i - (p + 4), by lia⟩
    rw [show p + 4 + j - p = j + 1 + 1 + 1 + 1 by lia]
    simp only [List.getElem?_cons_succ, List.getElem?_drop]

theorem X2Core.push (hr : X2Core t m) (h0 : 0 < h) (hh : h < 2 ^ 32) (v0 : 0 < v) (hv : v < 2 ^ 32) : X2Core { t with ws := pushW t.ws (4 * setOf h) (placeW h v) } (put m h v) := by
  have hq := ConLecheX86.Model.FormSets.setOf_lt h
  have hc := places_count
  have hp : 4 * setOf h + 4 ≤ t.ws.length := by rw [hr.len]; lia
  have hg := pushW_getD (w := placeW h v) hp
  refine ⟨(pushW_len hp).trans hr.len, hr.wrap, fun i hi hn => ?_, fun q hq' => ?_⟩
  · show lo32 ((pushW t.ws _ _).getD i _) ≠ 0 ∧ hi32 ((pushW t.ws _ _).getD i _) ≠ 0
    replace hn : (pushW t.ws (4 * setOf h) (placeW h v)).getD i 0#64 ≠ 0#64 := hn
    rw [hg] at hn ⊢
    split at hn
    · rename_i h1; rw [ite_eq_left h1]; exact hr.key i hi hn
    rename_i h1; rw [ite_eq_right h1]
    split at hn
    · rename_i h2; rw [ite_eq_left h2, placeW_lo hh, placeW_hi hh hv]; lia
    rename_i h2; rw [ite_eq_right h2]
    split at hn
    · rename_i h3; rw [ite_eq_left h3]; exact hr.key _ (by lia) hn
    · rename_i h3; rw [ite_eq_right h3]; exact hr.key i hi hn
  · rw [ConLecheX86.Model.FormSets.at_put]
    show fourOf (pushW t.ws _ _) q = _
    unfold fourOf
    simp only [hg]
    by_cases he : setOf h = q
    · subst he
      have h1 : ¬ 4 * setOf h + 1 = 4 * setOf h := by lia
      have h2 : ¬ 4 * setOf h + 2 = 4 * setOf h := by lia
      have h3 : ¬ 4 * setOf h + 3 = 4 * setOf h := by lia
      rw [ite_eq_left rfl, ← hr.says _ hq]
      simp only [Nat.lt_irrefl, if_false, if_true, show ¬ 4 * setOf h + 1 < 4 * setOf h by lia, show ¬ 4 * setOf h + 2 < 4 * setOf h by lia, show ¬ 4 * setOf h + 3 < 4 * setOf h by lia, h1, h2, h3,
        show 4 * setOf h + 1 < 4 * setOf h + 4 by lia, show 4 * setOf h + 2 < 4 * setOf h + 4 by lia, show 4 * setOf h + 3 < 4 * setOf h + 4 by lia]
      have e : placeOf (placeW h v) = some (h, v) := by
        unfold placeOf; rw [ite_eq_right (placeW_ne h0 hh), placeW_lo hh, placeW_hi hh hv]
      rw [e]; rfl
    · rw [ite_eq_right he, ← hr.says _ hq']
      have hj : ∀ j, j < 4 → (if 4 * q + j < 4 * setOf h then t.ws.getD (4 * q + j) 0#64 else if 4 * q + j = 4 * setOf h then placeW h v else if 4 * q + j < 4 * setOf h + 4 then
          t.ws.getD (4 * q + j - 1) 0#64 else t.ws.getD (4 * q + j) 0#64) = t.ws.getD (4 * q + j) 0#64 := fun j hj => by
        by_cases h1 : 4 * q + j < 4 * setOf h
        · rw [ite_eq_left h1]
        · rw [ite_eq_right h1, ite_eq_right (by lia), ite_eq_right (by lia)]
      have a0 := hj 0 (by decide)
      rw [Nat.add_zero] at a0
      rw [a0, hj 1 (by decide), hj 2 (by decide), hj 3 (by decide)]
      rfl

theorem put_isEmpty (m : Sets) (h v : Nat) : (put m h v).isEmpty = false := by
  unfold put; exact Std.HashMap.isEmpty_insert

theorem X2Rel.push (hr : X2Rel t m) (h0 : 0 < h) (hh : h < 2 ^ 32) (v0 : 0 < v) (hv : v < 2 ^ 32) :
    X2Rel { t with ws := pushW t.ws (4 * setOf h) (placeW h v), top := 2, on := 1#32 } (put m h v) := by
  have hc := hr.toX2Core.push h0 hh v0 hv
  refine ⟨⟨hc.len, hc.wrap, hc.key, hc.says⟩, ?_, ?_⟩ <;> rw [put_isEmpty] <;> rfl

/-- **The emptied table.** -/
theorem X2Rel.empty {b : BitVec 64} (hb : b.toNat + x2Bytes < 2 ^ 64) : X2Rel ⟨b, List.replicate (2 ^ x2Lg) 0#64, 1, 0#32⟩ ∅ := by
  have hz : ∀ i, (List.replicate (2 ^ x2Lg) 0#64).getD i 0#64 = 0#64 := fun i => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  refine ⟨⟨List.length_replicate .., hb, fun i _ h0 => absurd (hz i) h0, fun q _ => ?_⟩, ?_, ?_⟩
  · show fourOf (List.replicate (2 ^ x2Lg) 0#64) q = _
    unfold fourOf at'
    rw [hz, hz, hz, hz, placeOf_zero, Std.HashMap.getElem?_empty]; rfl
  · show 1 = _; rw [Std.HashMap.isEmpty_empty]; rfl
  · show 0#32 = _; rw [Std.HashMap.isEmpty_empty]; rfl

theorem X2Rel.top_one (hr : X2Rel t m) (h1 : t.top = 1) : (∀ i, i < 2 ^ x2Lg → t.ws.getD i 0#64 = 0#64) ∧ m.isEmpty = true := by
  have he : m.isEmpty = true := by
    cases h : m.isEmpty with
    | true => rfl
    | false => have := hr.top; rw [h, h1] at this; exact absurd this (by decide)
  refine ⟨fun i hi => ?_, he⟩
  have hc := places_count
  have hs := hr.says (i / 4) (by lia)
  have hm : at' m (i / 4) = {} := by unfold at'; rw [Std.HashMap.getElem?_of_isEmpty he]; rfl
  rw [hm] at hs
  unfold fourOf at hs
  have hp : ∀ w, placeOf w = none → w = 0#64 := fun w h => by
    unfold placeOf at h; split at h
    · assumption
    · cases h
  have a := congrArg Four.a hs; have b := congrArg Four.b hs; have c := congrArg Four.c hs; have d := congrArg Four.d hs
  dsimp only at a b c d
  obtain h | h | h | h : i = 4 * (i / 4) ∨ i = 4 * (i / 4) + 1 ∨ i = 4 * (i / 4) + 2 ∨ i = 4 * (i / 4) + 3 := by lia
  · rw [h]; exact hp _ a
  · rw [h]; exact hp _ b
  · rw [h]; exact hp _ c
  · rw [h]; exact hp _ d

end ConLecheX86.F2.Prove.Kept.SecondX
