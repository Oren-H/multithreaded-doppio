import ConLecheX86.F2.Prove.Kept.RuleGet
import ConLecheX86.F2.Prove.Kept.RulePutC
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.Compose.LinkF8.Rule

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Kept ConLecheX86.Prove.View

namespace ConLecheX86.F2.Compose.LinkF8.Rule

/-! ## The slot -/

/-! ## The read -/

/-- **`rule_get`'s answer is the model's probe** (`ruleBody`): the body on `some`, 0 on `none`. -/
theorem rule_read_side {σ : RState} {r q : DImg} (hr : SideRel σ r q) {c cj us : Nat} (hc1 : 1 ≤ c)
    (hc : c < 2 ^ 32) (hcj : cj < 2 ^ 32) (hus : us < 2 ^ 32) :
    ruleRead r c cj us = match σ.ruleBody.get? (c, cj, us) with | none => 0 | some v => v :=
  ConLecheX86.Compose.LinkF8.rule_read_side hr hc1 hc hcj hus

/-! ## The write -/

/-- **`rule_put`'s write is the model's `putRule`** (the whole view's `SideRel` after). -/
theorem rule_put_side {σ : RState} {r q : DImg} (hr : SideRel σ r q) {c cj us v : Nat} (hc1 : 1 ≤ c)
    (hc : c < 2 ^ 32) (hcj : cj < 2 ^ 32) (hus : us < 2 ^ 32) (hv : v < 2 ^ 32) :
    SideRel (σ.putRule (c, cj, us) v)
      (r.put (r.slotOf (ruleHash c cj us)) (keyW c us) (BitVec.ofNat 64 (cj + v * 2 ^ 32))) q :=
  ConLecheX86.Compose.LinkF8.rule_put_side hr hc1 hc hcj hus hv

/-- `putRuleBody`'s step. -/
def rulePutS (fe : EnvV) (σ : RState) (k : Handle × Handle × Handle) (v : Handle) : RState :=
  if fe.base.declared σ.store k.1 then σ.putRule k v else σ

theorem rule_new_side {fe : EnvV} {σ : RState} {q : DImg} {x : ConLecheX86.F2.Prove.Kept.PArgs}
    (hr : SideRel σ x.tab q) (hc1 : 1 ≤ x.c) (hc : x.c < 2 ^ 32) (hcj : x.cj < 2 ^ 32) (hus : x.us < 2 ^ 32)
    (hv : x.body < 2 ^ 32) (hg : (x.au.getD (x.c + 4) 0#32).toNat ≠ 0 ↔ fe.base.declared σ.store x.c = true) :
    SideRel (rulePutS fe σ (x.c, x.cj, x.us) x.body) (ConLecheX86.F2.Prove.Kept.ruleNew x) q := by
  unfold rulePutS ConLecheX86.F2.Prove.Kept.ruleNew
  by_cases h0 : (x.au.getD (x.c + 4) 0#32).toNat = 0
  · have hd : fe.base.declared σ.store x.c = false := by
      cases hdc : fe.base.declared σ.store x.c
      · rfl
      · exact absurd (hg.mpr hdc) (by rw [h0]; decide)
    rw [if_pos h0]
    show SideRel (if fe.base.declared σ.store x.c = true then _ else _) _ _
    rw [hd, if_neg (by decide)]
    exact hr
  · have hd : fe.base.declared σ.store x.c = true := hg.mp h0
    rw [if_neg h0]
    show SideRel (if fe.base.declared σ.store x.c = true then _ else _) _ _
    rw [if_pos hd]
    exact rule_put_side hr hc1 hc hcj hus hv

theorem nw_eq (us : List (BitVec 32)) (n : Nat) :
    ConLecheX86.F2.Prove.Env.nw us n = (us.getD (n + 4) 0#32).toNat := by
  show (ConLecheX86.Prove.Store.u64At us (n + 4)).toNat / 2 ^ 0 % 2 ^ 32 = _
  rw [Nat.pow_zero, Nat.div_one, ConLecheX86.Prove.Store.u64At_low]; rfl

theorem guard_of_envRep {st : Store} {V : EnvV} {img : ConLecheX86.Prove.Store.StoreImg2}
    {e : ConLecheX86.Prove.Env.EnvImg} (hE : ConLecheX86.F2.Prove.Env.EnvRep st V img e) {c : Handle} {v : NodeN}
    (hn : st.node? c = some (.n v)) :
    (img.us.getD (c + 4) 0#32).toNat ≠ 0 ↔ V.base.declared st c = true := by
  have hw := hE.word c v hn
  rw [← nw_eq]
  unfold EnvT.declared EnvT.findH
  constructor
  · intro h0
    have hd : st.declOf c ≠ 0 := fun h => h0 (hw.1.mp h)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hd
    rw [hk]
    have ho := hw.2 k hk
    have hlt : k < e.off.length := by
      rcases Nat.lt_or_ge k e.off.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at ho; cases ho
    rw [hE.off_len] at hlt
    simp only [Array.getElem?_eq_getElem hlt, Option.isSome_some]
  · intro hs h0
    have hd := hw.1.mpr h0
    rw [hd] at hs
    simp at hs

theorem rule_new_env {fe : EnvV} {σ : RState} {q : DImg} {x : ConLecheX86.F2.Prove.Kept.PArgs}
    {img : ConLecheX86.Prove.Store.StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg} (hr : SideRel σ x.tab q)
    (hE : ConLecheX86.F2.Prove.Env.EnvRep σ.store fe img e) (hws : x.au = img.us) {v : NodeN}
    (hn : σ.store.node? x.c = some (.n v)) (hc1 : 1 ≤ x.c) (hc : x.c < 2 ^ 32) (hcj : x.cj < 2 ^ 32)
    (hus : x.us < 2 ^ 32) (hv : x.body < 2 ^ 32) :
    SideRel (rulePutS fe σ (x.c, x.cj, x.us) x.body) (ConLecheX86.F2.Prove.Kept.ruleNew x) q :=
  rule_new_side hr hc1 hc hcj hus hv (by rw [hws]; exact guard_of_envRep hE hn)

end ConLecheX86.F2.Compose.LinkF8.Rule
