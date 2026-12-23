import ConLecheX86.Prove.F11.G2.EnvForms
import ConLecheX86.Prove.F1.ApplyLN

open Kraken.X64

namespace ConLecheX86.Prove.F11.Blk.PartFreshNames

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Leaf

theorem name_node_of_cinfoLive {st : Store} {c : CInfoH} (h : G2.CInfoLive st c) :
    ∃ v, st.node? c.cv.name = some (.n v) := by
  cases c with
  | axiomInfo _ => exact absurd h not_false
  | defnInfo _ _ _ => exact absurd h not_false
  | thmInfo _ => exact absurd h not_false
  | indInfo _ _ => exact ConLecheX86.Prove.F1.Apply.live_of_decodeN h.1.2.1
  | ctorInfo _ _ _ _ => exact ConLecheX86.Prove.F1.Apply.live_of_decodeN h.1.2.1
  | recInfo _ _ _ _ _ => exact ConLecheX86.Prove.F1.Apply.live_of_decodeN h.2.1

/-- **`Fresh.names` for a list of live constant records.** This is the `names` field of
`Env.Block.Fresh st L` verbatim, so the producer applies it as `Fresh.mk (names_of_csLive hlive) _ _`. The arm
supplies `hlive` from `G.csLive`. -/
theorem names_of_csLive {st : Store} {L : List CInfoH} (h : ∀ c ∈ L, G2.CInfoLive st c) :
    ∀ c ∈ L, ∃ v, st.node? c.cv.name = some (.n v) :=
  fun c hc => name_node_of_cinfoLive (h c hc)

end ConLecheX86.Prove.F11.Blk.PartFreshNames
