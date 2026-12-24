import ConLecheX86.M3k.Memo
import ConLecheX86.Prove.F7.Knot

open Kraken.X64

open ConLecheX86.Model
open ConLecheX86.Prove.F7 (LiveE)

namespace ConLecheX86.Prove.Kept.RBA.Live

def LiveRB (s : RState) : Prop := ∀ key w, s.RuleHas key w → LiveE s.store w

/-- **The cell write keeps `LiveRB`** when the written value is live. -/
theorem liveRB_putRule {s : RState} {k : Handle × Handle × Handle} {v : Handle} (hl : LiveRB s)
    (hv : LiveE s.store v) : LiveRB (s.putRule k v) := by
  intro key w hw
  have hs : (s.putRule k v).store = s.store := by rw [ConLecheX86.Link.RState.putRule_eq]
  rw [hs]
  rcases ConLecheX86.Link.RState.ruleHas_putRule hw with ⟨-, rfl⟩ | h
  · exact hv
  · exact hl key w h

theorem liveRB_step {s s' : RState} (hl : LiveRB s) (hc : s'.ruleC = s.ruleC) (hp : s'.spareC = s.spareC)
    (hold : ∀ h, LiveE s.store h → LiveE s'.store h) : LiveRB s' := by
  intro key w hw
  unfold RState.RuleHas at hw
  rw [hc, hp] at hw
  exact hold w (hl key w hw)

theorem liveRB_putRuleBody {s s1 : RState} {fe : EnvV} {k : Handle × Handle × Handle} {v : Handle}
    (hl : LiveRB s) (hc : s1.ruleC = s.ruleC) (hp : s1.spareC = s.spareC)
    (hold : ∀ h, LiveE s.store h → LiveE s1.store h) (hv : LiveE s1.store v) :
    LiveRB (if fe.base.declared s1.store k.1 then s1.putRule k v else s1) := by
  have h1 := liveRB_step hl hc hp hold
  split
  · exact liveRB_putRule h1 hv
  · exact h1

end ConLecheX86.Prove.Kept.RBA.Live
