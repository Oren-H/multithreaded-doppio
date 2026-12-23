import ConLecheX86.Prove.Env.Base
import ConLecheX86.M2.FactsH

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Kept ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.Prove.Env.FactsOk

/-! ## The H slots and the walk's positions -/

/-- H slot `i` (`S + 8192 + 4i`) as a number. -/
def hsl (hs : List (BitVec 32)) (i : Nat) : Nat := (hs.getD i 0#32).toNat

/-- **The well-known names in the H area** (`bi_init`'s post): slot `k.idx` holds `wk.get k`. -/
def WkSlots (hs : List (BitVec 32)) (wk : Wk) : Prop := ∀ k : WkN, hsl hs k.idx = wk.get k

/-- The word where constant `k`'s CREC starts, or the first free word `et` when there is none
(`k = |consts|`). The saved `S_ENV_TOP` of `decl_step` is `eb + 8 * startOf e |E0.consts|`. -/
def startOf (e : EnvImg) (k : Nat) : Nat := (e.off[k]?).getD e.et

/-- A name node. -/
def IsN (st : Store) (h : Handle) : Prop := ∃ v, st.node? h = some (.n v)

/-- The kind byte of a record. -/
def ckind : CInfoH → Nat
  | .axiomInfo _ => 1
  | .defnInfo .. => 2
  | .thmInfo _ => 3
  | .indInfo .. => 4
  | .ctorInfo .. => 5
  | .recInfo .. => 6

/-! ## The order of the tests -/

/-- The projection-table test at constant `k`: its table's constructor is declared (true when it has none). -/
def tabOk (st : Store) (E : EnvT) (wk : Wk) (e : EnvImg) (k : Nat) : Bool :=
  match tableOfK (EnvV.ofT E wk) e.ews e.off k with
  | some t => E.declared st t.ctor
  | none => true

/-- **What is left of D2's check from constant `i` on**: the rules of the constants `i ..` and the tables of
the CRECs `i ..`. -/
def restOk (st : Store) (E : EnvT) (wk : Wk) (e : EnvImg) (i : Nat) : Bool :=
  (E.consts.toList.drop i).all (recRulesH st E) &&
    ((List.range' i (E.consts.size - i)).filterMap (tableOfK (EnvV.ofT E wk) e.ews e.off)).all
      (fun t => E.declared st t.ctor)

/-- What is left of one recursor's rules from rule `j` on. -/
def rulesOk (st : Store) (E : EnvT) (rules : List RecRuleH) (j : Nat) : Bool :=
  (rules.drop j).all fun r => isCtorH st E r.ctor

theorem restOk_end (st : Store) (E : EnvT) (wk : Wk) (e : EnvImg) :
    restOk st E wk e E.consts.size = true := by
  unfold restOk
  rw [List.drop_eq_nil_of_le (by simp), Nat.sub_self]
  simp

/-- One CREC of the walk: its rules, its table, then the rest. -/
theorem restOk_step (st : Store) (E : EnvT) (wk : Wk) (e : EnvImg) {i : Nat} (hi : i < E.consts.size) :
    restOk st E wk e i = (recRulesH st E E.consts[i] && tabOk st E wk e i && restOk st E wk e (i + 1)) := by
  unfold restOk
  have h1 : E.consts.toList.drop i = E.consts[i] :: E.consts.toList.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons (by simpa using hi)]
    simp
  have h2 : List.range' i (E.consts.size - i) = i :: List.range' (i + 1) (E.consts.size - (i + 1)) := by
    rw [show E.consts.size - i = (E.consts.size - (i + 1)) + 1 by omega]
    rfl
  rw [h1, h2, List.all_cons, List.filterMap_cons]
  unfold tabOk
  cases tableOfK (EnvV.ofT E wk) e.ews e.off i with
  | none => simp only [Bool.and_true, Bool.and_assoc]
  | some t =>
    simp only [List.all_cons]
    cases recRulesH st E E.consts[i] <;> cases E.declared st t.ctor <;> simp

theorem rulesOk_end (st : Store) (E : EnvT) (rules : List RecRuleH) :
    rulesOk st E rules rules.length = true := by
  simp [rulesOk]

theorem rulesOk_step (st : Store) (E : EnvT) (rules : List RecRuleH) {j : Nat} (hj : j < rules.length) :
    rulesOk st E rules j = (isCtorH st E rules[j].ctor && rulesOk st E rules (j + 1)) := by
  simp only [rulesOk, List.drop_eq_getElem_cons hj, List.all_cons]

theorem recRulesH_rec (st : Store) (E : EnvT) (v : CValH) (mI rP : Nat) (isK : Bool) (rules : List RecRuleH) :
    recRulesH st E (.recInfo v mI rP isK rules) = rulesOk st E rules 0 := by
  rfl

theorem recRulesH_of_ne (st : Store) (E : EnvT) {c : CInfoH} (hc : ckind c ≠ 6) : recRulesH st E c = true := by
  cases c <;> first | rfl | exact absurd rfl hc

/-- `Nat`'s trio: all three declared or none (the text's two compares of the first test with the others). -/
theorem natTrioH_eq (st : Store) (E : EnvT) (wk : Wk) :
    natTrioH st E wk = ((E.declared st (wk.get .natName) == E.declared st (wk.get .natZeroName)) &&
      (E.declared st (wk.get .natName) == E.declared st (wk.get .natSuccName))) := by
  unfold natTrioH
  cases E.declared st (wk.get .natName) <;> cases E.declared st (wk.get .natZeroName) <;>
    cases E.declared st (wk.get .natSuccName) <;> rfl

theorem factsOkH_eq (st : Store) (E0 E : EnvT) (wk : Wk) (e : EnvImg) (hle : E0.consts.size ≤ E.consts.size)
    (ht : E.tables.toList = (List.range E.consts.size).filterMap (tableOfK (EnvV.ofT E wk) e.ews e.off))
    (ht0 : E0.tables.toList = (List.range E0.consts.size).filterMap (tableOfK (EnvV.ofT E wk) e.ews e.off)) :
    factsOkH st E0 E wk = (natTrioH st E wk && boolH st E wk && restOk st E wk e E0.consts.size) := by
  have hrg : List.range E.consts.size =
      List.range E0.consts.size ++ List.range' E0.consts.size (E.consts.size - E0.consts.size) := by
    have h := @List.range'_append_1 0 E0.consts.size (E.consts.size - E0.consts.size)
    rw [Nat.zero_add, Nat.add_sub_cancel' hle] at h
    rw [List.range_eq_range', List.range_eq_range', h]
  have hsplit : E.tables.toList.drop E0.tables.size =
      (List.range' E0.consts.size (E.consts.size - E0.consts.size)).filterMap
        (tableOfK (EnvV.ofT E wk) e.ews e.off) := by
    rw [ht, hrg, List.filterMap_append, ← ht0]
    have hl : E0.tables.size = E0.tables.toList.length := by simp
    rw [hl, List.drop_left]
  unfold factsOkH restOk
  rw [hsplit]
  simp only [Bool.and_assoc]

/-- A name that decodes is a name node. -/
theorem isN_of_decodeN {st : Store} {h : Handle} {N : Name} (hN : st.decodeN h = some N) : IsN st h := by
  rw [Store.decodeN] at hN
  cases hn : st.node? h with
  | none => simp [Store.viewN?, hn] at hN
  | some nd =>
    cases nd with
    | n v => exact ⟨v, hn⟩
    | _ => simp [Store.viewN?, hn] at hN

/-- Every member of a list whose `mapM` is some has an image. -/
theorem mapM_some_of_mem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ x ∈ xs, ∃ y, f x = some y
  | [], _, _, x, hx => absurd hx (by simp)
  | a :: xs, ys, h, x, hx => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hxs : xs.mapM f with
      | none => simp [ha, hxs] at h
      | some bs =>
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨b, ha⟩
        · exact mapM_some_of_mem hxs x hx'

/-- A table that decodes has a constructor that decodes. -/
theorem ctor_of_decPT {st : Store} {t : ProjTableH} {p : ProjTable} (h : st.decPT t = some p) :
    ∃ N, st.decodeN t.ctor = some N := by
  cases hN : st.decodeN t.ctor with
  | none => cases hs : st.decodeN t.structName <;> simp [Store.decPT, hN, hs] at h
  | some N => exact ⟨N, rfl⟩

/-- A rule that decodes has a constructor that decodes. -/
theorem ctor_of_decRule {st : Store} {r : RecRuleH} {rr : RecRule} (h : st.decRule r = some rr) :
    ∃ N, st.decodeN r.ctor = some N := by
  cases hN : st.decodeN r.ctor with
  | none => simp [Store.decRule, hN] at h
  | some N => exact ⟨N, rfl⟩

/-- A recursor record that decodes has rules that decode. -/
theorem rules_of_decCI {st : Store} {v : CValH} {mI rP : Nat} {isK : Bool} {rules : List RecRuleH}
    {ci : ConstantInfo} (h : st.decCI (.recInfo v mI rP isK rules) = some ci) :
    ∃ rs, rules.mapM st.decRule = some rs := by
  cases hrs : rules.mapM st.decRule with
  | none => cases hcv : st.decCV v <;> simp [Store.decCI, hcv, hrs] at h
  | some rs => exact ⟨rs, rfl⟩

/-- A table that decodes: its constants and its tables decode. -/
theorem decode_parts {st : Store} {E : EnvT} (hd : (E.decode st).isSome) :
    (∃ cs, E.consts.toList.mapM st.decCI = some cs) ∧ (∃ ts, E.tables.toList.mapM st.decPT = some ts) := by
  unfold EnvT.decode at hd
  cases h1 : E.consts.toList.mapM st.decCI with
  | none => simp [h1] at hd
  | some cs =>
    cases h2 : E.tables.toList.mapM st.decPT with
    | none => simp [h1, h2] at hd
    | some ts => exact ⟨⟨cs, rfl⟩, ⟨ts, rfl⟩⟩

section Rep
variable {st : Store} {E : EnvT} {wk : Wk} {img : StoreImg} {e : EnvImg}

theorem kindOf_crec {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c) :
    kindOf ws o = ckind c := by
  obtain ⟨-, -, -, -, hk⟩ := hc
  unfold kindOf
  cases c <;> simp only [KindAt] at hk <;> first | exact hk | exact hk.1

/-- The well-known names are name nodes. -/
theorem wk_isN (hwk : WkOK st wk) (k : WkN) : IsN st (wk.get k) := by
  exact isN_of_decodeN (hwk k)

end Rep

end ConLecheX86.Prove.Env.FactsOk
