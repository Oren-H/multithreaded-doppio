import ConLecheX86.FlushCone.Cap16.RecFrame
import ConLecheX86.FlushCone.Cap16.PartEnvGate

open Kraken.X64

set_option linter.unusedVariables false

open ConLecheX86.Model ConLecheX86.Prove.Env
open ConLecheX86.Prove.Store (fld)
open ConLecheX86.Prove.Cap16.EnvFrame

namespace ConLecheX86.Prove.Cap16.LaidRun

/-! ## The fire record by position -/

theorem fireNamed_kframe {ws ws' : List (BitVec 64)} {lim o : Nat} {c : CInfoH}
    (h : ConLecheX86.Prove.Env.Laid.FireNamed ws o) (hc : CRecOK ws lim o c)
    (ka : KAgree ws ws' o c) : ConLecheX86.Prove.Env.Laid.FireNamed ws' o := by
  have hre : rulesExtent ws' o = rulesExtent ws o := ka.rules_eq
  have hfb : fireBase ws' o = fireBase ws o := ka.fireBase_eq
  have h' : kindOf ws o = 6 → FireWalked ws o →
      ¬ (fld (ws.getD (fireBase ws o) 0) 0 8 = 1 ∨ fld (ws.getD (fireBase ws o) 0) 0 8 = 2) ∨
        (∃ i, i < (rulesExtent ws o).2 / 2 ∧
          fld (ws.getD ((rulesExtent ws o).1 + 2 * i + 1) 0) 32 32 = fireBase ws o) ∨
        (rulesExtent ws o).2 = 0 := h
  show kindOf ws' o = 6 → FireWalked ws' o →
      ¬ (fld (ws'.getD (fireBase ws' o) 0) 0 8 = 1 ∨ fld (ws'.getD (fireBase ws' o) 0) 0 8 = 2) ∨
        (∃ i, i < (rulesExtent ws' o).2 / 2 ∧
          fld (ws'.getD ((rulesExtent ws' o).1 + 2 * i + 1) 0) 32 32 = fireBase ws' o) ∨
        (rulesExtent ws' o).2 = 0
  intro h6' hne'
  rw [ka.kind_eq] at h6'
  have hne : FireWalked ws o := ka.fireWalked_iff.mp hne'
  have he1 : (fireExtent ws o).1 = fireBase ws o := rfl
  have hp := fireExtent_pos ws o
  have hw : ws'.getD (fireBase ws o) 0 = ws.getD (fireBase ws o) 0 := by
    obtain ⟨v, mI, rP, isK, rules, rfl⟩ := rec_of_kind hc.2.2.2.2 h6'
    exact ka.runs _ (Or.inr (Or.inr ⟨hne.1, by omega, by omega⟩))
  rw [hre, hfb]
  rcases h' h6' hne with hn | ⟨i, hi, hfi⟩ | hz
  · left; rw [hw]; exact hn
  · right; left
    exact ⟨i, hi, by rw [ka.rule_word hc h6' hi]; exact hfi⟩
  · right; right; exact hz

/-! ## The tails -/

/-! ## `LaidOut` -/

theorem laidOut_mk {ws ws' : List (BitVec 64)} {lim o : Nat} {c c' : CInfoH}
    (ht' : TailsIn ws' o c') (hfa : ConLecheX86.Prove.Cap16.FireAtW ws o)
    (hfn : ConLecheX86.Prove.Env.Laid.FireNamed ws o) (hc : CRecOK ws lim o c)
    (ka : KAgree ws ws' o c) : ConLecheX86.Prove.Env.Laid.LaidOut ws' o c' :=
  ⟨(ConLecheX86.Prove.Cap16.EnvGate.tailsIn_laid ws' o c').2 ht',
    (ConLecheX86.Prove.Cap16.EnvGate.fireAtW_laid ws' o).2 (FireAtW.kframe hfa hc ka),
    fireNamed_kframe hfn hc ka⟩

/-- **The same with the old row's two fire facts read off its `LaidOut`** (`EnvRep.laid`'s value at that row). -/
theorem laidOut_mk_of_laid {ws ws' : List (BitVec 64)} {lim o : Nat} {c c' : CInfoH}
    (ht' : TailsIn ws' o c') (h : ConLecheX86.Prove.Env.Laid.LaidOut ws o c) (hc : CRecOK ws lim o c)
    (ka : KAgree ws ws' o c) : ConLecheX86.Prove.Env.Laid.LaidOut ws' o c' :=
  laidOut_mk ht' ((ConLecheX86.Prove.Cap16.EnvGate.fireAtW_laid ws o).1 h.2.1) h.2.2 hc ka

/-- **The kind-3 word crosses the write too** (`EnvRep.of_write`'s `hthm0`, from `EnvRep.thm0` at the old row):
`u32At ws (o + 2) 1` IS the high half of word `o + 2`, which `KAgree` keeps, and the kind byte is word 0. -/
theorem thm0_kframe {ws ws' : List (BitVec 64)} {o : Nat} {c : CInfoH} (ka : KAgree ws ws' o c)
    (h : kindOf ws o = 3 → u32At ws (o + 2) 1 = 0) : kindOf ws' o = 3 → u32At ws' (o + 2) 1 = 0 := by
  intro h3
  rw [ka.kind_eq] at h3
  show fld (ws'.getD (o + 2) 0) 32 32 = 0
  rw [ka.w2hi]
  exact h h3

end ConLecheX86.Prove.Cap16.LaidRun
