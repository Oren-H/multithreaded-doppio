import ConLecheX86.M3k.Model
import ConLecheX86.Prove.F7.Knot

open Kraken.X64

open ConLecheX86.Model
open ConLecheX86.Prove.F7 (LiveE)

namespace ConLecheX86.Prove.Kept.RBA.Live

/-- The T10 answers of `s` are live in `s`'s store. -/
def LiveRB (s : RState) : Prop := ∀ key w, s.ruleBody.get? key = some w → LiveE s.store w

/-- **The cell write keeps `LiveRB`** when the written value is live. -/
theorem liveRB_putRule {s : RState} {k : Handle × Handle × Handle} {v : Handle} (hl : LiveRB s)
    (hv : LiveE s.store v) : LiveRB (s.putRule k v) := by
  intro key w hw
  show LiveE s.store w
  simp only [RState.putRule, RState.ruleBody] at hw
  by_cases hs : ruleSlot s.sideLog k = ruleSlot s.sideLog key
  · rw [hs, Std.HashMap.getElem?_insert_self] at hw
    dsimp only at hw
    split at hw
    · cases hw
      exact hv
    · cases hw
  · rw [Std.HashMap.getElem?_insert, if_neg (by simpa using hs)] at hw
    exact hl key w (by simpa only [RState.ruleBody] using hw)

/-- **A step that keeps T10's cells and `sideLog` and keeps live handles live keeps `LiveRB`.** -/
theorem liveRB_step {s s' : RState} (hl : LiveRB s) (hc : s'.ruleC = s.ruleC) (hlog : s'.sideLog = s.sideLog)
    (hold : ∀ h, LiveE s.store h → LiveE s'.store h) : LiveRB s' := by
  intro key w hw
  have : s'.ruleBody.get? key = s.ruleBody.get? key := by
    simp only [RState.ruleBody, hc, hlog]
  exact hold w (hl key w (this ▸ hw))

/-- **`rule_body_at`'s put step keeps `LiveRB`**: from `s` (where it holds) the compute step reaches `s1` (T10 and
`sideLog` unchanged, live handles stay live, the body `v` live in `s1`'s store); `putRuleBody fe k v`'s state, in
both cases of its guard, has every T10 answer live. -/
theorem liveRB_putRuleBody {s s1 : RState} {fe : EnvV} {k : Handle × Handle × Handle} {v : Handle}
    (hl : LiveRB s) (hc : s1.ruleC = s.ruleC) (hlog : s1.sideLog = s.sideLog)
    (hold : ∀ h, LiveE s.store h → LiveE s1.store h) (hv : LiveE s1.store v) :
    LiveRB (if fe.base.declared s1.store k.1 then s1.putRule k v else s1) := by
  have h1 := liveRB_step hl hc hlog hold
  split
  · exact liveRB_putRule h1 hv
  · exact h1

end ConLecheX86.Prove.Kept.RBA.Live
