import ConLecheX86.FlushCone.Cap16.PromoteRecInst
import ConLecheX86.FlushCone.Cap16.PartFireLive

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom EnvRep CRecOK crecSize kindOf KindAt u32At tableOfK listWords
  ListAt c5Of RuleAt FireAt)
open ConLecheX86.Cap16 (denoteAgree)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.Prove.Cap16.RecInv

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top ConLecheX86.Prove.Cap16.EnvFrame
open ConLecheX86.Prove.Cap16.TopValue ConLecheX86.Prove.Cap16.RecRho ConLecheX86.Prove.Cap16.RecMem

variable [X86WP.XHost]

/-! ## The record by position across the write -/

omit [X86WP.XHost] in
theorem new_fire_named {ws : List (BitVec 64)} {o p : Nat} {run : List (BitVec 32)}
    (hr : RunIn ws o p run) (hp : fld (ws.getD (o + 4) 0) 32 32 = p)
    (hfo : ∀ i, i < fld (ws.getD (o + 4) 0) 0 32 →
      fld ((setHalves ws (2 * p) run).getD (p + 2 * i + 1) 0) 32 32 =
        fld (ws.getD (p + 2 * i + 1) 0) 32 32)
    (hfk : FireWalked ws o → fireKind (setHalves ws (2 * p) run) o = fireKind ws o)
    (h : ConLecheX86.Prove.Env.Laid.FireNamed ws o) :
    ConLecheX86.Prove.Env.Laid.FireNamed (setHalves ws (2 * p) run) o := by
  show ConLecheX86.Prove.Cap16.EnvFacts.FireNamedW (setHalves ws (2 * p) run) o
  replace h : ConLecheX86.Prove.Cap16.EnvFacts.FireNamedW ws o :=
    ConLecheX86.Prove.Cap16.EnvFacts.fireNamedW_of_laid h
  have hre : rulesExtent (setHalves ws (2 * p) run) o = rulesExtent ws o := by
    simp only [rulesExtent, hr.hdr 4 (by omega)]
  have hfb : fireBase (setHalves ws (2 * p) run) o = fireBase ws o := hr.fb_eq
  intro h6 hw
  have h6' : kindOf ws o = 6 := by rw [← hr.kind_eq]; exact h6
  have hw' : FireWalked ws o := hr.walked.mp hw
  have hkb : fld ((setHalves ws (2 * p) run).getD (fireBase ws o) 0) 0 8 =
      fld (ws.getD (fireBase ws o) 0) 0 8 := by
    have hk := hfk hw'
    unfold fireKind at hk
    rw [hfb] at hk
    exact hk
  rcases h h6' hw' with hnk | ⟨i, hi, hiq⟩ | hz
  · exact Or.inl (by rw [hfb, hkb]; exact hnk)
  · refine Or.inr (Or.inl ⟨i, by rw [hre]; exact hi, ?_⟩)
    have hi' : i < fld (ws.getD (o + 4) 0) 0 32 := by simp only [rulesExtent] at hi; omega
    have e : (rulesExtent ws o).1 = p := hp
    rw [hre, hfb, e, hfo i hi', ← e]
    exact hiq
  · exact Or.inr (Or.inr (by rw [hre]; exact hz))

/-! ## The premise at the arm -/

end ConLecheX86.Prove.Cap16.RecInv
