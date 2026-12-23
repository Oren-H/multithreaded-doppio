import ConLecheX86.FlushCone.Cap16.PromoteRecEnv

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open ConLecheX86.Prove.Store (fld)
open ConLecheX86.Prove.Env (u32At)
open ConLecheX86.Prove.Env.Halves (halves length_halves)
open ConLecheX86.Prove.Cap16.EnvFrame (setHalves halves_getD_in halves_getD_out)

namespace ConLecheX86.Prove.Cap16.RecMem

open ConLecheX86.Prove.Cap16

variable [X86WP.XHost]

/-! ## One half of the new words -/

theorem u32At_in (ws : List (BitVec 64)) (j : Nat) (vs : List (BitVec 32)) (hj : j + vs.length ≤ 2 * ws.length)
    (q m : Nat) (h1 : j ≤ 2 * q + m) (h2 : 2 * q + m < j + vs.length) :
    u32At (setHalves ws j vs) q m = (vs.getD (2 * q + m - j) 0).toNat := by
  rw [← toNat_half_u32At, show 2 * q + m = j + (2 * q + m - j) by omega,
    halves_getD_in ws j vs hj _ (by omega), Nat.add_sub_cancel_left]

/-- The low half of a word, as `u32At` reads it. -/
theorem fld_lo (ws : List (BitVec 64)) (r : Nat) : fld (ws.getD r 0) 0 32 = u32At ws r 0 := by
  simp [u32At]

/-- The high half of a word, as `u32At` reads it. -/
theorem fld_hi (ws : List (BitVec 64)) (r : Nat) : fld (ws.getD r 0) 32 32 = u32At ws r 1 := by
  simp [u32At]

/-! ## The rules' halves -/

/-- Half `4 i + k` of the rules' run is `u32` number `k` of rule `i`. -/
theorem flatMap_ruleU32_getD : ∀ (rs : List Rule) (i k : Nat) (r : Rule), rs[i]? = some r → k < 4 →
    (rs.flatMap ruleU32).getD (4 * i + k) 0 = (ruleU32 r).getD k 0
  | [], _, _, _, h, _ => by simp at h
  | r0 :: rs, 0, k, r, h, hk => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rw [Nat.mul_zero, Nat.zero_add, List.flatMap_cons, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp only [ruleU32, List.length_cons, List.length_nil]; omega)]
  | r0 :: rs, i + 1, k, r, h, hk => by
    simp only [List.getElem?_cons_succ] at h
    rw [List.flatMap_cons, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp only [ruleU32, List.length_cons, List.length_nil]; omega),
      ← List.getD_eq_getElem?_getD,
      show 4 * (i + 1) + k - (ruleU32 r0).length = 4 * i + k by
        simp only [ruleU32, List.length_cons, List.length_nil]; omega]
    exact flatMap_ruleU32_getD rs i k r h hk

/-- The run's first `4 n` halves are the rules'. -/
theorem recRun_getD_rules (ws : List (BitVec 64)) (p n : Nat) (rs' : List Rule) (fi' : Fire)
    (hn : rs'.length = n) (m : Nat) (hm : m < 4 * n) :
    (recRun ws p n rs' fi').getD m 0 = (rs'.flatMap ruleU32).getD m 0 := by
  unfold recRun
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [length_rules, hn]; exact hm)]

theorem recRun_getD_fire (ws : List (BitVec 64)) (p n : Nat) (rs' : List Rule) (fi' : Fire)
    (hn : rs'.length = n) (m : Nat) :
    (recRun ws p n rs' fi').getD (4 * n + m) 0 = (fireU32 fi' (fireOf ws p n).2.1).getD m 0 := by
  unfold recRun
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [length_rules, hn]; omega), length_rules, hn, Nat.add_sub_cancel_left]

/-- **Rule `i` in the new words**: its four `u32` are the callee's rule `i`. -/
theorem rule_new (ws : List (BitVec 64)) (p n : Nat) (rs' : List Rule) (fi' : Fire)
    (hj : 2 * p + (recRun ws p n rs' fi').length ≤ 2 * ws.length) (hn : rs'.length = n)
    (i : Nat) (r' : Rule) (hr : rs'[i]? = some r') :
    u32At (setHalves ws (2 * p) (recRun ws p n rs' fi')) (p + 2 * i) 0 = r'.ctor.toNat ∧
      u32At (setHalves ws (2 * p) (recRun ws p n rs' fi')) (p + 2 * i) 1 = r'.nfields.toNat ∧
      u32At (setHalves ws (2 * p) (recRun ws p n rs' fi')) (p + 2 * i + 1) 0 = r'.rhs.toNat ∧
      u32At (setHalves ws (2 * p) (recRun ws p n rs' fi')) (p + 2 * i + 1) 1 = r'.fire.toNat := by
  have hi : i < n := by rw [← hn]; exact (List.getElem?_eq_some_iff.mp hr).1
  have hl : (recRun ws p n rs' fi').length = 4 * n + (fireU32 fi' (fireOf ws p n).2.1).length := by
    unfold recRun; rw [List.length_append, length_rules, hn]
  have key : ∀ k, k < 4 → ∀ q m, 2 * q + m = 2 * p + (4 * i + k) →
      u32At (setHalves ws (2 * p) (recRun ws p n rs' fi')) q m = ((ruleU32 r').getD k 0).toNat := by
    intro k hk q m he
    rw [u32At_in ws (2 * p) _ hj q m (by omega) (by rw [hl]; omega), show 2 * q + m - 2 * p = 4 * i + k by omega,
      recRun_getD_rules ws p n rs' fi' hn _ (by omega), flatMap_ruleU32_getD rs' i k r' hr hk]
  exact ⟨key 0 (by omega) _ _ (by omega), key 1 (by omega) _ _ (by omega), key 2 (by omega) _ _ (by omega),
    key 3 (by omega) _ _ (by omega)⟩

theorem fireU32_kind (f : Fire) (pad : List (BitVec 32)) : (fireU32 f pad).getD 0 0 = f.kind := by
  unfold fireU32; split
  · rfl
  · split <;> rfl

theorem fireU32_count (f : Fire) (pad : List (BitVec 32)) :
    (fireU32 f pad).getD 1 0 = BitVec.ofNat 32 f.lev.length := by
  unfold fireU32; split
  · rfl
  · split <;> rfl

theorem fireU32_lev (f : Fire) (pad : List (BitVec 32)) (j : Nat) (hj : j < f.lev.length)
    (hk : f.kind.toNat % 256 = 1 ∨ f.kind.toNat % 256 = 2) :
    (fireU32 f pad).getD (2 + j) 0 = f.lev.getD j 0 := by
  rcases hk with hk | hk
  · rw [fireU32_one pad hk, fireU32One, show 2 + j = j + 1 + 1 by omega, List.getD_cons_succ, List.getD_cons_succ,
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
  · rw [fireU32_two pad hk, fireU32Two, show 2 + j = j + 1 + 1 by omega, List.getD_cons_succ, List.getD_cons_succ,
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

theorem fireU32_pinc (f : Fire) (pad : List (BitVec 32)) (hk : f.kind.toNat % 256 = 1) :
    (fireU32 f pad).getD (2 + f.lev.length + pad.length) 0 = BitVec.ofNat 32 f.pins.length := by
  rw [fireU32_one pad hk, fireU32One, show 2 + f.lev.length + pad.length = f.lev.length + pad.length + 1 + 1 by omega,
    List.getD_cons_succ, List.getD_cons_succ, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), show f.lev.length + pad.length - f.lev.length = pad.length by omega,
    List.getElem?_append_right (by omega), Nat.sub_self]
  rfl

theorem fireU32_pin (f : Fire) (pad : List (BitVec 32)) (j : Nat) (hj : j < f.pins.length)
    (hk : f.kind.toNat % 256 = 1) :
    (fireU32 f pad).getD (3 + f.lev.length + pad.length + j) 0 = f.pins.getD j 0 := by
  rw [fireU32_one pad hk, fireU32One, show 3 + f.lev.length + pad.length + j = f.lev.length + pad.length + (j + 1) + 1 + 1 by omega,
    List.getD_cons_succ, List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega),
    show f.lev.length + pad.length + (j + 1) - f.lev.length = pad.length + (j + 1) by omega,
    List.getElem?_append_right (by omega), show pad.length + (j + 1) - pad.length = j + 1 by omega,
    List.getElem?_cons_succ]

end ConLecheX86.Prove.Cap16.RecMem
