import ConLecheX86.Prove.F11.StreamForm
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F11.RuleBinds
import ConLecheX86.Prove.F7.KFacts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11

namespace ConLecheX86.Compose.Bridge.B18

open ConLecheX86.Prove.Lvl.Zeroness (split8 any_of)

/-! ## The model step -/

/-- The callee's model run, opened: `stripLams n e` ran to `q` on the same states. -/
theorem strip_ok (I : IndCtx RState) {n : Nat} {e : Handle} {σ σ' : RState} {v : Option Handle}
    (h : (do
      let r ← @stripLams RState I n e
      Pure.pure (r.map (·.2)) : RM (Option Handle)) σ = .ok (v, σ')) :
    ∃ q, @stripLams RState I n e σ = .ok (q, σ') ∧ v = q.map (·.2) := by
  revert h
  simp only [bind, StateT.bind, Pure.pure, StateT.pure]
  cases hq : @stripLams RState I n e σ with
  | error x => intro h; cases h
  | ok p =>
    obtain ⟨q, σ1⟩ := p
    intro h
    cases h
    exact ⟨q, rfl, rfl⟩

/-- A body: `ruleBinds rP r` returns `()` on the strip's end state. -/
theorem rb_ok (I : IndCtx RState) {rP : Nat} {r : RecRuleH} {σ σ' : RState} {p : List Handle × Handle}
    (h : @stripLams RState I (rP + r.nfields) r.rhs σ = .ok (some p, σ')) :
    @ruleBinds RState I rP r σ = .ok ((), σ') := by
  simp only [ruleBinds, bind, StateT.bind, h]
  rfl

end ConLecheX86.Compose.Bridge.B18

namespace ConLecheX86.Compose.Bridge.B18

open ConLecheX86.Prove.Lvl.Zeroness (split8 any_of)

/-! ## The return, in the F11 form -/

variable [XHost] (T : TierI)

/-! ## The cut -/

inductive Cut | entry

end ConLecheX86.Compose.Bridge.B18
