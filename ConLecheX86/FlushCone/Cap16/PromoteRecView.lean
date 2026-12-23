import ConLecheX86.FlushCone.Cap16.PromoteRecRead
import ConLecheX86.M2.FlushEnv

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open ConLecheX86.Model
open ConLecheX86.Prove.Store (fld)
open ConLecheX86.Prove.Env (u32At FireAt RuleAt ListAt listWords KindAt)
open ConLecheX86.Prove.Env.Halves (halves length_halves)
open ConLecheX86.Prove.Cap16.EnvFrame (setHalves halves_getD_in getD_halves getD_setHalves_out)

namespace ConLecheX86.Prove.Cap16.RecMem

open ConLecheX86.Prove.Cap16

variable [X86WP.XHost]

/-! ## The old words, as the callee's input run -/

/-- The run the callee is handed: the old rules and the old fire record. -/
abbrev oldRun (ws : List (BitVec 64)) (p n : Nat) : List (BitVec 32) :=
  recRun ws p n (rulesAt ws p n) (fireOf ws p n).1

theorem old_half (ws : List (BitVec 64)) (p n : Nat) (h2 : 2 * p + 4 * n + 2 ≤ 2 * ws.length)
    (hlen : 2 * p + recLen ws p n ≤ 2 * ws.length) (m : Nat) (hm : m < recLen ws p n) :
    (halves ws).getD (2 * p + m) 0 = (oldRun ws p n).getD m 0 := by
  obtain ⟨hx, -, -⟩ := run_eq ws p n h2 hlen
  unfold oldRun recRun
  rw [← hx, List.extract_eq_take_drop, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hm, List.getElem?_drop]

theorem length_fire_old (ws : List (BitVec 64)) (p n : Nat) (h2 : 2 * p + 4 * n + 2 ≤ 2 * ws.length)
    (hlen : 2 * p + recLen ws p n ≤ 2 * ws.length) :
    (fireU32 (fireOf ws p n).1 (fireOf ws p n).2.1).length = (fireOf ws p n).2.2 := by
  obtain ⟨hx, hn0, hp⟩ := run_eq ws p n h2 hlen
  have hl := length_halves ws
  have hxl := congrArg List.length hx
  rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left, List.length_take, List.length_drop,
    List.length_append, length_rules, hn0] at hxl
  have hrl : recLen ws p n = 4 * n + (fireOf ws p n).2.2 := rfl
  omega

/-- The kind byte is the low byte of the kind cell. -/
theorem kind_byte (w : BitVec 64) : fld w 0 32 % 256 = fld w 0 8 := by
  have e32 : (2 : Nat) ^ 32 = 4294967296 := rfl
  have e8 : (2 : Nat) ^ 8 = 256 := rfl
  simp only [fld, Nat.pow_zero, Nat.div_one, e32, e8]
  omega

theorem fireAt_ext (ws : List (BitVec 64)) (f : Nat) (h : 2 * f + 2 ≤ (halves ws).length) :
    (fireAt ws f).2.2 =
      if fld (ws.getD f 0) 0 8 = 1 then 2 + (fireLev ws f + padLen (fireLev ws f) + 1 + u32At ws (firePinW ws f) 0)
      else if fld (ws.getD f 0) 0 8 = 2 then 2 + (fireLev ws f + padLen (fireLev ws f))
      else 2 := by
  have hL : (((halves ws).drop (2 * f)).getD 1 0).toNat = fireLev ws f := half_at ws f 1
  have hP : ((((halves ws).drop (2 * f)).drop 2).getD (fireLev ws f + padLen (fireLev ws f)) 0).toNat =
      u32At ws (firePinW ws f) 0 := by
    rw [drop_drop', getD_drop', show 2 * f + 2 + (fireLev ws f + padLen (fireLev ws f)) =
      2 * firePinW ws f + 0 by rw [pad_add]; unfold firePinW; omega, toNat_half_u32At]
  rw [fireAt, fireFrom_cons _ (by rw [List.length_drop]; omega)]
  by_cases h1 : fld (ws.getD f 0) 0 8 = 1
  · rw [if_pos h1]
    rw [← kb_half ws f] at h1
    rw [fireFrom_one _ h1]
    simp only [fireFromOne, hL]
    rw [hP]
  · rw [if_neg h1]
    by_cases h2 : fld (ws.getD f 0) 0 8 = 2
    · rw [if_pos h2]
      rw [← kb_half ws f] at h2
      rw [fireFrom_two _ h2]
      simp only [fireFromTwo, hL]
    · rw [if_neg h2]
      rw [← kb_half ws f] at h1 h2
      rw [fireFrom_other _ h1 h2]

theorem fireAt_ext_one (ws : List (BitVec 64)) (f : Nat) (h : 2 * f + 2 ≤ (halves ws).length)
    (hk : fld (ws.getD f 0) 0 8 = 1) :
    (fireAt ws f).2.2 = 2 + (fireLev ws f + padLen (fireLev ws f) + 1 + u32At ws (firePinW ws f) 0) := by
  rw [fireAt_ext ws f h, if_pos hk]

theorem fireAt_ext_two (ws : List (BitVec 64)) (f : Nat) (h : 2 * f + 2 ≤ (halves ws).length)
    (hk : fld (ws.getD f 0) 0 8 = 2) :
    (fireAt ws f).2.2 = 2 + (fireLev ws f + padLen (fireLev ws f)) := by
  rw [fireAt_ext ws f h, if_neg (by omega), if_pos hk]

theorem fireAt_ext_other (ws : List (BitVec 64)) (f : Nat) (h : 2 * f + 2 ≤ (halves ws).length)
    (h1 : fld (ws.getD f 0) 0 8 ≠ 1) (h2 : fld (ws.getD f 0) 0 8 ≠ 2) : (fireAt ws f).2.2 = 2 := by
  rw [fireAt_ext ws f h, if_neg h1, if_neg h2]

/-- Every kind's run holds its kind and count cells. -/
theorem two_le_length_fireU32 (f : Fire) (pad : List (BitVec 32)) : 2 ≤ (fireU32 f pad).length := by
  rw [length_fireU32]; split
  · omega
  · split <;> omega

/-! ## The handle lists, position by position -/

/-- **Rule by rule**: if the callee's handle words are `g` of the input's, rule `i`'s two are. -/
theorem ruleHs_map {g : Nat → Nat} : ∀ (rs rs' : List Rule), ruleHs rs' = (ruleHs rs).map g →
    ∀ (i : Nat) (r r' : Rule), rs[i]? = some r → rs'[i]? = some r' →
      r'.ctor.toNat = g r.ctor.toNat ∧ r'.rhs.toNat = g r.rhs.toNat
  | [], _, _, i, r, r', h, _ => by simp at h
  | _ :: _, [], _, i, r, r', _, h' => by simp at h'
  | r0 :: rs, r0' :: rs', h, 0, r, r', h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h1; subst h2
    simp only [ruleHs, List.flatMap_cons, Rule.hs, List.map_append, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.cons.injEq] at h
    exact ⟨h.1, h.2.1⟩
  | r0 :: rs, r0' :: rs', h, i + 1, r, r', h1, h2 => by
    simp only [List.getElem?_cons_succ] at h1 h2
    simp only [ruleHs, List.flatMap_cons, Rule.hs, List.map_append, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.cons.injEq] at h
    exact ruleHs_map rs rs' h.2.2 i r r' h1 h2

/-- A list mapped `g` after `toNat`, entry by entry. -/
theorem map_toNat_getD {g : Nat → Nat} {l l' : List (BitVec 32)} (h : l'.map (·.toNat) = (l.map (·.toNat)).map g)
    (j : Nat) (hj : j < l.length) : (l'.getD j 0).toNat = g (l.getD j 0).toNat := by
  have hl : l'.length = l.length := by
    have := congrArg List.length h; simp only [List.length_map] at this; exact this
  have hj' : j < l'.length := by omega
  have e := congrArg (fun x => x[j]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj', Option.map_some] at e
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    List.getElem?_eq_getElem hj', Option.getD_some, Option.getD_some]
  exact Option.some.inj e

section Run

variable (ws : List (BitVec 64)) (p n : Nat) (rs' : List Rule) (fi' : Fire)

theorem u32_old (h2 : 2 * p + 4 * n + 2 ≤ 2 * ws.length) (hlen : 2 * p + recLen ws p n ≤ 2 * ws.length)
    (q m k : Nat) (he : 2 * q + m = 2 * p + k) (hk : k < recLen ws p n) :
    u32At ws q m = ((oldRun ws p n).getD k 0).toNat := by
  rw [← toNat_half_u32At, he, old_half ws p n h2 hlen k hk]

theorem u32_new (h2 : 2 * p + 4 * n + 2 ≤ 2 * ws.length) (hlen : 2 * p + recLen ws p n ≤ 2 * ws.length)
    (hn : rs'.length = n) (hlv : fi'.lev.length = (fireOf ws p n).1.lev.length)
    (hpn : fi'.pins.length = (fireOf ws p n).1.pins.length) (hkd : fi'.kind = (fireOf ws p n).1.kind)
    (q m k : Nat) (he : 2 * q + m = 2 * p + k) (hk : k < recLen ws p n) :
    u32At (setHalves ws (2 * p) (recRun ws p n rs' fi')) q m = ((recRun ws p n rs' fi').getD k 0).toNat := by
  have hl := length_recRun ws p n h2 hlen rs' fi' hn hlv hpn hkd
  rw [u32At_in ws (2 * p) (recRun ws p n rs' fi') (by rw [hl]; exact hlen) q m (by omega) (by rw [hl]; omega),
    show 2 * q + m - 2 * p = k by omega]

theorem word_out (h2 : 2 * p + 4 * n + 2 ≤ 2 * ws.length) (hlen : 2 * p + recLen ws p n ≤ 2 * ws.length)
    (hn : rs'.length = n) (hlv : fi'.lev.length = (fireOf ws p n).1.lev.length)
    (hpn : fi'.pins.length = (fireOf ws p n).1.pins.length) (hkd : fi'.kind = (fireOf ws p n).1.kind)
    (q : Nat) (hq : q + 1 ≤ p) :
    (setHalves ws (2 * p) (recRun ws p n rs' fi')).getD q 0 = ws.getD q 0 := by
  have hl := length_recRun ws p n h2 hlen rs' fi' hn hlv hpn hkd
  exact getD_setHalves_out ws (2 * p) (recRun ws p n rs' fi') (by rw [hl]; exact hlen) q (Or.inl (by omega))

/-- Old rule `i`'s four `u32`. -/
theorem rule_old (h2 : 2 * p + 4 * n + 2 ≤ 2 * ws.length) (hlen : 2 * p + recLen ws p n ≤ 2 * ws.length)
    (i : Nat) (r : Rule) (hr : (rulesAt ws p n)[i]? = some r) (k : Nat) (hk : k < 4) (q m : Nat)
    (he : 2 * q + m = 2 * p + (4 * i + k)) :
    u32At ws q m = ((ruleU32 r).getD k 0).toNat := by
  obtain ⟨-, hn0, -⟩ := run_eq ws p n h2 hlen
  have hi : i < n := by rw [← hn0]; exact (List.getElem?_eq_some_iff.mp hr).1
  rw [u32_old ws p n h2 hlen q m (4 * i + k) he (by show 4 * i + k < 4 * n + (fireOf ws p n).2.2; omega), oldRun,
    recRun_getD_rules ws p n _ _ hn0 (4 * i + k) (by omega), flatMap_ruleU32_getD _ i k r hr hk]

/-- Old fire half `j`. -/
theorem fire_old (h2 : 2 * p + 4 * n + 2 ≤ 2 * ws.length) (hlen : 2 * p + recLen ws p n ≤ 2 * ws.length)
    (q m j : Nat) (he : 2 * q + m = 2 * (p + 2 * n) + j)
    (hj : j < (fireU32 (fireOf ws p n).1 (fireOf ws p n).2.1).length) :
    u32At ws q m = ((fireU32 (fireOf ws p n).1 (fireOf ws p n).2.1).getD j 0).toNat := by
  obtain ⟨-, hn0, -⟩ := run_eq ws p n h2 hlen
  have hf := length_fire_old ws p n h2 hlen
  rw [u32_old ws p n h2 hlen q m (4 * n + j) (by omega) (by show 4 * n + j < 4 * n + (fireOf ws p n).2.2; omega), oldRun,
    recRun_getD_fire ws p n _ _ hn0]

/-- New fire half `j`. -/
theorem fire_new' (h2 : 2 * p + 4 * n + 2 ≤ 2 * ws.length) (hlen : 2 * p + recLen ws p n ≤ 2 * ws.length)
    (hn : rs'.length = n) (hlv : fi'.lev.length = (fireOf ws p n).1.lev.length)
    (hpn : fi'.pins.length = (fireOf ws p n).1.pins.length) (hkd : fi'.kind = (fireOf ws p n).1.kind)
    (q m j : Nat) (he : 2 * q + m = 2 * (p + 2 * n) + j)
    (hj : j < (fireU32 (fireOf ws p n).1 (fireOf ws p n).2.1).length) :
    u32At (setHalves ws (2 * p) (recRun ws p n rs' fi')) q m = ((fireU32 fi' (fireOf ws p n).2.1).getD j 0).toNat := by
  have hf := length_fire_old ws p n h2 hlen
  rw [u32_new ws p n rs' fi' h2 hlen hn hlv hpn hkd q m (4 * n + j) (by omega) (by show 4 * n + j < 4 * n + (fireOf ws p n).2.2; omega),
    recRun_getD_fire ws p n _ _ hn]

/-- A fire half the callee left as it was is the same `u32`. -/
theorem fire_same (h2 : 2 * p + 4 * n + 2 ≤ 2 * ws.length) (hlen : 2 * p + recLen ws p n ≤ 2 * ws.length)
    (hn : rs'.length = n) (hlv : fi'.lev.length = (fireOf ws p n).1.lev.length)
    (hpn : fi'.pins.length = (fireOf ws p n).1.pins.length) (hkd : fi'.kind = (fireOf ws p n).1.kind)
    (q m j : Nat) (he : 2 * q + m = 2 * (p + 2 * n) + j)
    (hj : j < (fireU32 (fireOf ws p n).1 (fireOf ws p n).2.1).length)
    (heq : (fireU32 fi' (fireOf ws p n).2.1).getD j 0 = (fireU32 (fireOf ws p n).1 (fireOf ws p n).2.1).getD j 0) :
    u32At (setHalves ws (2 * p) (recRun ws p n rs' fi')) q m = u32At ws q m := by
  rw [fire_new' ws p n rs' fi' h2 hlen hn hlv hpn hkd q m j he hj, heq, fire_old ws p n h2 hlen q m j he hj]

end Run

theorem fire_hs_lev {g : Nat → Nat} {fi fi' : Fire} (hkd : fi'.kind = fi.kind) (hlv : fi'.lev.length = fi.lev.length)
    (hfh : fi'.hs = fi.hs.map g) (hk : fi.kind.toNat % 256 = 1 ∨ fi.kind.toNat % 256 = 2) :
    fi'.lev.map (·.toNat) = (fi.lev.map (·.toNat)).map g := by
  unfold Fire.hs at hfh
  rw [hkd] at hfh
  rcases hk with hk | hk
  · rw [if_pos hk, if_pos hk] at hfh
    simp only [List.map_append] at hfh
    exact (List.append_inj hfh (by simp only [List.length_map]; exact hlv)).1
  · have h1 : ¬ (fi.kind.toNat % 256 = 1) := by omega
    rw [if_neg h1, if_neg h1, if_pos hk, if_pos hk] at hfh
    exact hfh

theorem fire_hs_pins {g : Nat → Nat} {fi fi' : Fire} (hkd : fi'.kind = fi.kind) (hlv : fi'.lev.length = fi.lev.length)
    (hfh : fi'.hs = fi.hs.map g) (hk : fi.kind.toNat % 256 = 1) :
    fi'.pins.map (·.toNat) = (fi.pins.map (·.toNat)).map g := by
  unfold Fire.hs at hfh
  rw [hkd, if_pos hk, if_pos hk] at hfh
  simp only [List.map_append] at hfh
  exact (List.append_inj hfh (by simp only [List.length_map]; exact hlv)).2

/-! ## The fire record and the rules, as the view reads them in the new words -/

theorem lev_new (ws : List (BitVec 64)) (p n : Nat) (rs' : List Rule) (fi' : Fire) {g : Nat → Nat}
    (h2 : 2 * p + 4 * n + 2 ≤ 2 * ws.length) (hlen : 2 * p + recLen ws p n ≤ 2 * ws.length)
    (hn : rs'.length = n) (hlv : fi'.lev.length = (fireOf ws p n).1.lev.length)
    (hpn : fi'.pins.length = (fireOf ws p n).1.pins.length) (hkd : fi'.kind = (fireOf ws p n).1.kind)
    (hk12 : (fireOf ws p n).1.kind.toNat % 256 = 1 ∨ (fireOf ws p n).1.kind.toNat % 256 = 2)
    (hlevs : fi'.lev.map (·.toNat) = ((fireOf ws p n).1.lev.map (·.toNat)).map g)
    (lv : List Nat) (hc1 : u32At ws (p + 2 * n) 1 = lv.length)
    (hv : ∀ i (hi : i < lv.length), u32At ws (p + 2 * n + 1) i = lv[i])
    (hL : (fireOf ws p n).1.lev.length = u32At ws (p + 2 * n) 1 ∧
      ∀ i, i < u32At ws (p + 2 * n) 1 → ((fireOf ws p n).1.lev.getD i 0).toNat = u32At ws (p + 2 * n + 1) i) :
    ∀ i (hi : i < (lv.map g).length),
      u32At (setHalves ws (2 * p) (recRun ws p n rs' fi')) (p + 2 * n + 1) i = (lv.map g)[i] := by
  intro i hi
  have hFl := length_fireU32_lev12 (fireOf ws p n).2.1 hk12
  have hi' : i < lv.length := by rw [List.length_map] at hi; exact hi
  have hiL : i < (fireOf ws p n).1.lev.length := by omega
  rw [List.getElem_map, fire_new' ws p n rs' fi' h2 hlen hn hlv hpn hkd (p + 2 * n + 1) i (2 + i) (by omega) (by omega),
    fireU32_lev fi' _ i (by omega) (by rw [hkd]; exact hk12), map_toNat_getD hlevs i hiL, hL.2 i (by omega), hv i hi']

theorem fire_at_new (ws : List (BitVec 64)) (lim p n : Nat) (rs' : List Rule) (fi' : Fire) {g : Nat → Nat}
    (h2 : 2 * p + 4 * n + 2 ≤ 2 * ws.length) (hlen : 2 * p + recLen ws p n ≤ 2 * ws.length)
    (hn : rs'.length = n) (hkd : fi'.kind = (fireOf ws p n).1.kind)
    (hlv : fi'.lev.length = (fireOf ws p n).1.lev.length)
    (hpn : fi'.pins.length = (fireOf ws p n).1.pins.length)
    (hfh : fi'.hs = (fireOf ws p n).1.hs.map g)
    (f : Nat) (hf : f = 0 ∨ f = p + 2 * n) (fr : RecRuleFireH) (h : FireAt ws lim f fr) :
    FireAt (setHalves ws (2 * p) (recRun ws p n rs' fi')) lim f (fr.mapH g) := by
  rcases hf with rfl | rfl
  · cases fr with
    | plain => exact rfl
    | levels lv => obtain ⟨h0, -⟩ := h; omega
    | nested lv ps => obtain ⟨h0, -⟩ := h; omega
  obtain ⟨-, hn0, hpad⟩ := run_eq ws p n h2 hlen
  have hH := length_halves ws
  have hF2 := two_le_length_fireU32 (fireOf ws p n).1 (fireOf ws p n).2.1
  have hF : (fireU32 (fireOf ws p n).1 (fireOf ws p n).2.1).length = (fireAt ws (p + 2 * n)).2.2 :=
    length_fire_old ws p n h2 hlen
  have hlen' : 2 * p + (4 * n + (fireAt ws (p + 2 * n)).2.2) ≤ 2 * ws.length := hlen
  have hA : 2 * (p + 2 * n) + 2 ≤ (halves ws).length := by rw [hH]; omega
  have hX : 2 * (p + 2 * n) + (fireAt ws (p + 2 * n)).2.2 ≤ (halves ws).length := by rw [hH]; omega
  have hpl := pad_add (fireLev ws (p + 2 * n))
  have hL : ∀ (hk : fld (ws.getD (p + 2 * n) 0) 0 8 = 1 ∨ fld (ws.getD (p + 2 * n) 0) 0 8 = 2),
      (fireOf ws p n).1.lev.length = u32At ws (p + 2 * n) 1 ∧
      ∀ i, i < u32At ws (p + 2 * n) 1 → ((fireOf ws p n).1.lev.getD i 0).toNat = u32At ws (p + 2 * n + 1) i := by
    intro hk
    have hB : 2 * (p + 2 * n) + 2 + fireLev ws (p + 2 * n) ≤ (halves ws).length := by
      rcases hk with hk | hk
      · have hext := fireAt_ext_one ws (p + 2 * n) hA hk
        rw [hH]; omega
      · have hext := fireAt_ext_two ws (p + 2 * n) hA hk
        rw [hH]; omega
    exact fireAt_lev ws (p + 2 * n) hA hB hk
  have hK : (fireOf ws p n).1.kind.toNat = u32At ws (p + 2 * n) 0 := fireAt_kind ws (p + 2 * n) hA
  have hkn : fld ((setHalves ws (2 * p) (recRun ws p n rs' fi')).getD (p + 2 * n) 0) 0 32 =
      fld (ws.getD (p + 2 * n) 0) 0 32 := by
    rw [fld_lo, fld_lo]
    exact fire_same ws p n rs' fi' h2 hlen hn hlv hpn hkd (p + 2 * n) 0 0 (by omega) (by omega)
      (by rw [fireU32_kind, fireU32_kind, hkd])
  have hcn : fld ((setHalves ws (2 * p) (recRun ws p n rs' fi')).getD (p + 2 * n) 0) 32 32 =
      fld (ws.getD (p + 2 * n) 0) 32 32 := by
    rw [fld_hi, fld_hi]
    exact fire_same ws p n rs' fi' h2 hlen hn hlv hpn hkd (p + 2 * n) 1 1 (by omega) (by omega)
      (by rw [fireU32_count, fireU32_count, hlv])
  cases fr with
  | plain => show p + 2 * n = 0; exact h
  | levels lv =>
    obtain ⟨h0, hb, hk, hc, hv⟩ := h
    have hkf : (fireOf ws p n).1.kind.toNat % 256 = 2 := by rw [hK, ← fld_lo, kind_byte]; exact hk
    have hc1 : u32At ws (p + 2 * n) 1 = lv.length := by rw [← fld_hi]; exact hc
    refine ⟨h0, by rw [List.length_map]; exact hb, by rw [← kind_byte, hkn, kind_byte]; exact hk,
      by rw [hcn, hc, List.length_map], ?_⟩
    exact lev_new ws p n rs' fi' h2 hlen hn hlv hpn hkd (Or.inr hkf) (fire_hs_lev hkd hlv hfh (Or.inr hkf)) lv hc1 hv
      (hL (Or.inr hk))
  | nested lv ps =>
    obtain ⟨h0, hb, hk, hc, hv, hlb, hl0, hlp⟩ := h
    have hkf : (fireOf ws p n).1.kind.toNat % 256 = 1 := by rw [hK, ← fld_lo, kind_byte]; exact hk
    have hc1 : u32At ws (p + 2 * n) 1 = lv.length := by rw [← fld_hi]; exact hc
    have hpins := fire_hs_pins hkd hlv hfh hkf
    have hPw : firePinW ws (p + 2 * n) = p + 2 * n + 1 + (lv.length + 1) / 2 := by
      show p + 2 * n + 1 + (u32At ws (p + 2 * n) 1 + 1) / 2 = _
      rw [hc1]
    have hPin : (fireOf ws p n).1.pins.length = u32At ws (p + 2 * n + 1 + (lv.length + 1) / 2) 0 ∧
        ∀ i, i < u32At ws (p + 2 * n + 1 + (lv.length + 1) / 2) 0 →
          ((fireOf ws p n).1.pins.getD i 0).toNat = u32At ws (p + 2 * n + 1 + (lv.length + 1) / 2) (i + 1) := by
      have := fireAt_pins ws (p + 2 * n) hA hX hk
      rw [hPw] at this
      exact this
    have hpa := pad_add (fireOf ws p n).1.lev.length
    have hL1 := hL (Or.inl hk)
    have hLl : (fireOf ws p n).1.lev.length = lv.length := by rw [hL1.1, hc1]
    have hpad1 : (fireOf ws p n).2.1.length = padLen (fireOf ws p n).1.lev.length := by
      rw [hpad, padK_lev12 (Or.inl hkf)]
    have hFl : (fireU32 (fireOf ws p n).1 (fireOf ws p n).2.1).length =
        3 + (fireOf ws p n).1.lev.length + (fireOf ws p n).2.1.length + (fireOf ws p n).1.pins.length := by
      rw [length_fireU32, if_pos hkf]
    have hkf' : fi'.kind.toNat % 256 = 1 := by rw [hkd]; exact hkf
    have hP' : p + 2 * n + 1 + ((lv.map g).length + 1) / 2 = p + 2 * n + 1 + (lv.length + 1) / 2 := by
      rw [List.length_map]
    refine ⟨h0, by rw [List.length_map]; exact hb, by rw [← kind_byte, hkn, kind_byte]; exact hk,
      by rw [hcn, hc, List.length_map],
      lev_new ws p n rs' fi' h2 hlen hn hlv hpn hkd (Or.inl hkf) (fire_hs_lev hkd hlv hfh (Or.inl hkf)) lv hc1 hv hL1, ?_⟩
    rw [hP']
    refine ⟨by rw [List.length_map]; exact hlb, ?_, fun i hi => ?_⟩
    · have e1 := fireU32_pinc fi' (fireOf ws p n).2.1 hkf'
      have e2 := fireU32_pinc (fireOf ws p n).1 (fireOf ws p n).2.1 hkf
      rw [hlv, hpn] at e1
      rw [List.length_map, ← hl0]
      exact fire_same ws p n rs' fi' h2 hlen hn hlv hpn hkd (p + 2 * n + 1 + (lv.length + 1) / 2) 0
        (2 + (fireOf ws p n).1.lev.length + (fireOf ws p n).2.1.length) (by omega) (by omega) (by rw [e1, e2])
    · have hi' : i < ps.length := by rw [List.length_map] at hi; exact hi
      have hP1 := hPin.1
      have hip : i < (fireOf ws p n).1.pins.length := by omega
      have e3 := fireU32_pin fi' (fireOf ws p n).2.1 i (by omega) hkf'
      rw [hlv] at e3
      rw [List.getElem_map, fire_new' ws p n rs' fi' h2 hlen hn hlv hpn hkd (p + 2 * n + 1 + (lv.length + 1) / 2) (i + 1)
        (3 + (fireOf ws p n).1.lev.length + (fireOf ws p n).2.1.length + i) (by omega) (by omega),
        e3, map_toNat_getD hpins i hip, hPin.2 i (by omega), hlp i hi']

theorem rule_at_new (ws : List (BitVec 64)) (lim p n : Nat) (rs' : List Rule) (fi' : Fire) {g : Nat → Nat}
    (h2 : 2 * p + 4 * n + 2 ≤ 2 * ws.length) (hlen : 2 * p + recLen ws p n ≤ 2 * ws.length)
    (hn : rs'.length = n) (hkd : fi'.kind = (fireOf ws p n).1.kind)
    (hlv : fi'.lev.length = (fireOf ws p n).1.lev.length)
    (hpn : fi'.pins.length = (fireOf ws p n).1.pins.length)
    (hfh : fi'.hs = (fireOf ws p n).1.hs.map g)
    (hg : ruleHs rs' = (ruleHs (rulesAt ws p n)).map g)
    (hnf : rs'.map Rule.nfields = (rulesAt ws p n).map Rule.nfields)
    (hfo : rs'.map Rule.fire = (rulesAt ws p n).map Rule.fire)
    (i : Nat) (hi : i < n) (rl : RecRuleH) (hr : RuleAt ws lim (p + 2 * i) rl)
    (hf : u32At ws (p + 2 * i + 1) 1 = 0 ∨ u32At ws (p + 2 * i + 1) 1 = p + 2 * n) :
    RuleAt (setHalves ws (2 * p) (recRun ws p n rs' fi')) lim (p + 2 * i) (rl.mapH g) := by
  obtain ⟨-, hn0, -⟩ := run_eq ws p n h2 hlen
  obtain ⟨r, hr0⟩ : ∃ r, (rulesAt ws p n)[i]? = some r := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨r', hr1⟩ : ∃ r', rs'[i]? = some r' := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hl := length_recRun ws p n h2 hlen rs' fi' hn hlv hpn hkd
  obtain ⟨n0, n1, n2, n3⟩ := rule_new ws p n rs' fi' (by rw [hl]; exact hlen) hn i r' hr1
  have o0 : u32At ws (p + 2 * i) 0 = r.ctor.toNat :=
    rule_old ws p n h2 hlen i r hr0 0 (by omega) (p + 2 * i) 0 (by omega)
  have o1 : u32At ws (p + 2 * i) 1 = r.nfields.toNat :=
    rule_old ws p n h2 hlen i r hr0 1 (by omega) (p + 2 * i) 1 (by omega)
  have o2 : u32At ws (p + 2 * i + 1) 0 = r.rhs.toNat :=
    rule_old ws p n h2 hlen i r hr0 2 (by omega) (p + 2 * i + 1) 0 (by omega)
  have o3 : u32At ws (p + 2 * i + 1) 1 = r.fire.toNat :=
    rule_old ws p n h2 hlen i r hr0 3 (by omega) (p + 2 * i + 1) 1 (by omega)
  obtain ⟨hc, hh⟩ := ruleHs_map _ _ hg i r r' hr0 hr1
  have hnf' : r'.nfields = r.nfields := by
    have := congrArg (·[i]?) hnf
    simp only [List.getElem?_map, hr0, hr1, Option.map_some, Option.some.injEq] at this
    exact this
  have hfo' : r'.fire = r.fire := by
    have := congrArg (·[i]?) hfo
    simp only [List.getElem?_map, hr0, hr1, Option.map_some, Option.some.injEq] at this
    exact this
  obtain ⟨hb, h0, h1, h2', h3⟩ := hr
  rw [fld_lo, o0] at h0
  rw [fld_hi, o1] at h1
  rw [fld_lo, o2] at h2'
  rw [fld_hi] at h3
  simp only [RuleAt, RecRuleH.mapH]
  refine ⟨hb, ?_, ?_, ?_, ?_⟩
  · rw [fld_lo, n0, hc, h0]
  · rw [fld_hi, n1, hnf', h1]
  · rw [fld_lo, n2, hh, h2']
  · rw [fld_hi, n3, hfo', ← o3]
    exact fire_at_new ws lim p n rs' fi' h2 hlen hn hkd hlv hpn hfh _ hf rl.fire h3

theorem kind_rec_new (ws : List (BitVec 64)) (lim o p n : Nat) (rs' : List Rule) (fi' : Fire) {g : Nat → Nat}
    (h2 : 2 * p + 4 * n + 2 ≤ 2 * ws.length) (hlen : 2 * p + recLen ws p n ≤ 2 * ws.length)
    (hn : rs'.length = n) (hkd : fi'.kind = (fireOf ws p n).1.kind)
    (hlv : fi'.lev.length = (fireOf ws p n).1.lev.length)
    (hpn : fi'.pins.length = (fireOf ws p n).1.pins.length)
    (hfh : fi'.hs = (fireOf ws p n).1.hs.map g)
    (hg : ruleHs rs' = (ruleHs (rulesAt ws p n)).map g)
    (hnf : rs'.map Rule.nfields = (rulesAt ws p n).map Rule.nfields)
    (hfo : rs'.map Rule.fire = (rulesAt ws p n).map Rule.fire)
    (ho : o + 5 ≤ p) (hp : u32At ws (o + 4) 1 = p)
    {v v' : CValH} {mI rP : Nat} {isK : Bool} {rules : List RecRuleH}
    (hk : KindAt ws lim o (.recInfo v mI rP isK rules)) (hnr : rules.length = n)
    (hfa : ∀ i, i < n → u32At ws (p + 2 * i + 1) 1 = 0 ∨ u32At ws (p + 2 * i + 1) 1 = p + 2 * n) :
    KindAt (setHalves ws (2 * p) (recRun ws p n rs' fi')) lim o
      (.recInfo v' mI rP isK (rules.map (RecRuleH.mapH g))) := by
  have hw := fun q (hq : q + 1 ≤ p) => word_out ws p n rs' fi' h2 hlen hn hlv hpn hkd q hq
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := hk
  refine ⟨by rw [hw o (by omega)]; exact k0, by rw [hw o (by omega)]; exact k1,
    by rw [hw (o + 3) (by omega)]; exact k2, by rw [hw (o + 3) (by omega)]; exact k3,
    by rw [hw (o + 4) (by omega), List.length_map]; exact k4, fun i hi => ?_⟩
  have hi' : i < rules.length := by rw [List.length_map] at hi; exact hi
  have hR := k5 i hi'
  rw [fld_hi, hp] at hR
  rw [hw (o + 4) (by omega), fld_hi, hp, List.getElem_map]
  exact rule_at_new ws lim p n rs' fi' h2 hlen hn hkd hlv hpn hfh hg hnf hfo i (by omega) rules[i] hR
    (hfa i (by omega))

end ConLecheX86.Prove.Cap16.RecMem
