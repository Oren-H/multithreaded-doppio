import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Env (EnvImg CRecOK)

namespace ConLecheX86.F2.Prove.F11.Iota.RuleReadsFacts
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

open_if_ns ConLecheX86.F2.Prove.F11.Iota

/-- **The rule's field count is a u32**: the rule `i` of a REC CREC at its address. -/
theorem nfields_lt_of_ruleSlot {e : EnvImg} {r rb : BitVec 64} {ci : CInfoH} {i : Nat} {rl : RecRuleH}
    {rla : BitVec 64} (h : RuleSlot e r rb ci i rl rla) : rl.nfields < 2 ^ 32 := by
  obtain ⟨ws, lim, o, -, -, hok, ⟨cvF2, mI, rP, k, rulesF2, rfl⟩, hi, -⟩ := h
  obtain ⟨-, -, -, -, hk⟩ := hok
  simp only [ConLecheX86.Prove.Env.KindAt] at hk
  obtain ⟨-, -, -, -, -, hr⟩ := hk
  simp only [recRules] at hi
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨-, -, hnf, -, -⟩ := hr i hlt
  rw [hget] at hnf
  rw [← hnf]
  exact Nat.mod_lt _ (Nat.two_pow_pos 32)

end ConLecheX86.F2.Prove.F11.Iota.RuleReadsFacts
