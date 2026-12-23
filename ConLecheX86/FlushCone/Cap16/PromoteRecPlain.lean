import ConLecheX86.FlushCone.Cap16.PromoteRecView

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model
open ConLecheX86.Prove.Store (fld)
open ConLecheX86.Prove.Env (EnvImg EnvCells u32At FireAt RuleAt KindAt)
open ConLecheX86.Prove.Env.Halves (halves length_halves)
open ConLecheX86.Prove.Cap16.EnvFrame (EnvHole env_carve env_fill setHalves getD_setHalves_out)

namespace ConLecheX86.Prove.Cap16.RecMem

open ConLecheX86.Prove.Cap16

variable [XHost]

/-- The run the callee leaves when it walks no fire record: its rules. -/
abbrev rulesRun (rs' : List Rule) : List (BitVec 32) := rs'.flatMap ruleU32

theorem length_rulesRun (rs' : List Rule) : (rulesRun rs').length = 4 * rs'.length := length_rules rs'

/-- **The halves of the rules**: `rulesAt`. -/
theorem rules_eq (ws : List (BitVec 64)) (p n : Nat) (h : 2 * p + 4 * n ≤ 2 * ws.length) :
    (halves ws).extract (2 * p) (2 * p + 4 * n) = (rulesAt ws p n).flatMap ruleU32 ∧
      (rulesAt ws p n).length = n := by
  have hl := length_halves ws
  have hL : ((halves ws).drop (2 * p)).length = 2 * ws.length - 2 * p := by rw [List.length_drop]; omega
  obtain ⟨hr1, hr2⟩ := rulesFrom_spec ((halves ws).drop (2 * p)) n (by rw [hL]; omega)
  refine ⟨?_, hr2⟩
  rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left, ← hr1]

/-- **The carve of the rules alone.** -/
theorem rec_carve0 (S : BitVec 64) (e : EnvImg) (p n : Nat) (h : 2 * p + 4 * n ≤ 2 * e.ews.length) :
    EnvCells S e = (RuleCells (e.eb + BitVec.ofNat 64 (8 * p)) (rulesAt e.ews p n) ∗ EnvHole S e (2 * p) (4 * n)) := by
  obtain ⟨hx, hn⟩ := rules_eq e.ews p n h
  rw [env_carve S e (2 * p) (4 * n) h, hx, ← ruleCells_eq, addr1 e.eb (4 * (2 * p)) (8 * p) (by omega)]

/-- **The way back** for the rules alone. -/
theorem rec_fill0 (S : BitVec 64) (e : EnvImg) (p n : Nat) (h : 2 * p + 4 * n ≤ 2 * e.ews.length)
    (rs' : List Rule) (hn : rs'.length = n) :
    (RuleCells (e.eb + BitVec.ofNat 64 (8 * p)) rs' ∗ EnvHole S e (2 * p) (4 * n)) =
      EnvCells S (e.setHalves (2 * p) (rulesRun rs')) := by
  have hrl : (rulesRun rs').length = 4 * n := by rw [length_rulesRun, hn]
  rw [← env_fill S e (2 * p) (rulesRun rs') (by rw [hrl]; exact h), hrl, ruleCells_eq,
    addr1 e.eb (8 * p) (4 * (2 * p)) (by omega)]
  apply SepProp.Entails.antisymm <;> xent

section Run

variable (ws : List (BitVec 64)) (p n : Nat) (rs' : List Rule)

/-- **Old rule `i`'s four `u32`.** -/
theorem rule_old0 (h : 2 * p + 4 * n ≤ 2 * ws.length) (i : Nat) (r : Rule) (hr : (rulesAt ws p n)[i]? = some r)
    (k : Nat) (hk : k < 4) (q m : Nat) (he : 2 * q + m = 2 * p + (4 * i + k)) :
    u32At ws q m = ((ruleU32 r).getD k 0).toNat := by
  obtain ⟨hx, hn0⟩ := rules_eq ws p n h
  have hi : i < n := by rw [← hn0]; exact (List.getElem?_eq_some_iff.mp hr).1
  have hm : 4 * i + k < 4 * n := by omega
  rw [← toNat_half_u32At, he, ← flatMap_ruleU32_getD _ i k r hr hk, ← hx, List.extract_eq_take_drop,
    Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hm,
    List.getElem?_drop]

/-- **Rule `i` in the new words.** -/
theorem rule_new0 (h : 2 * p + 4 * n ≤ 2 * ws.length) (hn : rs'.length = n) (i : Nat) (r' : Rule)
    (hr : rs'[i]? = some r') :
    u32At (setHalves ws (2 * p) (rulesRun rs')) (p + 2 * i) 0 = r'.ctor.toNat ∧
      u32At (setHalves ws (2 * p) (rulesRun rs')) (p + 2 * i) 1 = r'.nfields.toNat ∧
      u32At (setHalves ws (2 * p) (rulesRun rs')) (p + 2 * i + 1) 0 = r'.rhs.toNat ∧
      u32At (setHalves ws (2 * p) (rulesRun rs')) (p + 2 * i + 1) 1 = r'.fire.toNat := by
  have hi : i < n := by rw [← hn]; exact (List.getElem?_eq_some_iff.mp hr).1
  have hl : (rulesRun rs').length = 4 * n := by rw [length_rulesRun, hn]
  have hj : 2 * p + (rulesRun rs').length ≤ 2 * ws.length := by rw [hl]; exact h
  have key : ∀ k, k < 4 → ∀ q m, 2 * q + m = 2 * p + (4 * i + k) →
      u32At (setHalves ws (2 * p) (rulesRun rs')) q m = ((ruleU32 r').getD k 0).toNat := by
    intro k hk q m he
    rw [u32At_in ws (2 * p) _ hj q m (by omega) (by rw [hl]; omega), show 2 * q + m - 2 * p = 4 * i + k by omega,
      flatMap_ruleU32_getD rs' i k r' hr hk]
  exact ⟨key 0 (by omega) _ _ (by omega), key 1 (by omega) _ _ (by omega), key 2 (by omega) _ _ (by omega),
    key 3 (by omega) _ _ (by omega)⟩

/-- A word below the rules is unchanged. -/
theorem word_out0 (h : 2 * p + 4 * n ≤ 2 * ws.length) (hn : rs'.length = n) (q : Nat) (hq : q + 1 ≤ p) :
    (setHalves ws (2 * p) (rulesRun rs')).getD q 0 = ws.getD q 0 := by
  have hl : (rulesRun rs').length = 4 * n := by rw [length_rulesRun, hn]
  exact getD_setHalves_out ws (2 * p) (rulesRun rs') (by rw [hl]; exact h) q (Or.inl (by omega))

end Run

theorem rule_at_new0 (ws : List (BitVec 64)) (lim p n : Nat) (rs' : List Rule) {g : Nat → Nat}
    (h : 2 * p + 4 * n ≤ 2 * ws.length) (hn : rs'.length = n)
    (hg : ruleHs rs' = (ruleHs (rulesAt ws p n)).map g)
    (hnf : rs'.map Rule.nfields = (rulesAt ws p n).map Rule.nfields)
    (hfo : rs'.map Rule.fire = (rulesAt ws p n).map Rule.fire)
    (i : Nat) (hi : i < n) (rl : RecRuleH) (hr : RuleAt ws lim (p + 2 * i) rl)
    (hf : u32At ws (p + 2 * i + 1) 1 = 0) :
    RuleAt (setHalves ws (2 * p) (rulesRun rs')) lim (p + 2 * i) (rl.mapH g) := by
  obtain ⟨-, hn0⟩ := rules_eq ws p n h
  obtain ⟨r, hr0⟩ : ∃ r, (rulesAt ws p n)[i]? = some r := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨r', hr1⟩ : ∃ r', rs'[i]? = some r' := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨n0, n1, n2, n3⟩ := rule_new0 ws p n rs' h hn i r' hr1
  have o0 : u32At ws (p + 2 * i) 0 = r.ctor.toNat :=
    rule_old0 ws p n h i r hr0 0 (by omega) (p + 2 * i) 0 (by omega)
  have o1 : u32At ws (p + 2 * i) 1 = r.nfields.toNat :=
    rule_old0 ws p n h i r hr0 1 (by omega) (p + 2 * i) 1 (by omega)
  have o2 : u32At ws (p + 2 * i + 1) 0 = r.rhs.toNat :=
    rule_old0 ws p n h i r hr0 2 (by omega) (p + 2 * i + 1) 0 (by omega)
  have o3 : u32At ws (p + 2 * i + 1) 1 = r.fire.toNat :=
    rule_old0 ws p n h i r hr0 3 (by omega) (p + 2 * i + 1) 1 (by omega)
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
  rw [fld_hi, hf] at h3
  simp only [RuleAt, RecRuleH.mapH]
  refine ⟨hb, ?_, ?_, ?_, ?_⟩
  · rw [fld_lo, n0, hc, h0]
  · rw [fld_hi, n1, hnf', h1]
  · rw [fld_lo, n2, hh, h2']
  · rw [fld_hi, n3, hfo', ← o3, hf]
    cases hfr : rl.fire with
    | plain => exact rfl
    | levels lv => rw [hfr] at h3; obtain ⟨h0', -⟩ := h3; omega
    | nested lv ps => rw [hfr] at h3; obtain ⟨h0', -⟩ := h3; omega

theorem kind_rec_new0 (ws : List (BitVec 64)) (lim o p n : Nat) (rs' : List Rule) {g : Nat → Nat}
    (h : 2 * p + 4 * n ≤ 2 * ws.length) (hn : rs'.length = n)
    (hg : ruleHs rs' = (ruleHs (rulesAt ws p n)).map g)
    (hnf : rs'.map Rule.nfields = (rulesAt ws p n).map Rule.nfields)
    (hfo : rs'.map Rule.fire = (rulesAt ws p n).map Rule.fire)
    (ho : o + 5 ≤ p) (hp : u32At ws (o + 4) 1 = p)
    {v v' : CValH} {mI rP : Nat} {isK : Bool} {rules : List RecRuleH}
    (hk : KindAt ws lim o (.recInfo v mI rP isK rules)) (hnr : rules.length = n)
    (hfa : ∀ i, i < n → u32At ws (p + 2 * i + 1) 1 = 0) :
    KindAt (setHalves ws (2 * p) (rulesRun rs')) lim o
      (.recInfo v' mI rP isK (rules.map (RecRuleH.mapH g))) := by
  have hw := fun q (hq : q + 1 ≤ p) => word_out0 ws p n rs' h hn q hq
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := hk
  refine ⟨by rw [hw o (by omega)]; exact k0, by rw [hw o (by omega)]; exact k1,
    by rw [hw (o + 3) (by omega)]; exact k2, by rw [hw (o + 3) (by omega)]; exact k3,
    by rw [hw (o + 4) (by omega), List.length_map]; exact k4, fun i hi => ?_⟩
  have hi' : i < rules.length := by rw [List.length_map] at hi; exact hi
  have hR := k5 i hi'
  rw [fld_hi, hp] at hR
  rw [hw (o + 4) (by omega), fld_hi, hp, List.getElem_map]
  exact rule_at_new0 ws lim p n rs' h hn hg hnf hfo i (by omega) rules[i] hR (hfa i (by omega))

end ConLecheX86.Prove.Cap16.RecMem
