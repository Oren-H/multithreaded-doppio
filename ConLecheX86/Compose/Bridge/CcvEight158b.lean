import ConLecheX86.Prove.F11.CcvEight158
import ConLecheX86.Compose.Bridge.B13
import ConLecheX86.Prove.F9.EnsureSort

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.F7
open ConLecheX86.Prove.F9.Arms (CcvI HOK calleeNeed)
open ConLecheX86.Prove.F11

namespace ConLecheX86.Compose.Bridge.CcvEight158b

/-- **A live level node is a live node** (the `viewL?` sibling of `CcvBridge`'s `liveN_of_liveE`). -/
theorem liveN_of_liveL {st : Store} {h : Handle} (hl : ConLecheX86.Prove.F9.ESort.LiveL st h) :
    ConLecheX86.Prove.F11.LiveN st h := by
  unfold ConLecheX86.Prove.F9.ESort.LiveL Store.viewL? at hl
  unfold ConLecheX86.Prove.F11.LiveN
  cases hn : st.nodes[h]? with
  | none => simp [Store.node?, hn] at hl
  | some e => rfl

section Eight

variable [XHost] (T : TierI)

end Eight

end ConLecheX86.Compose.Bridge.CcvEight158b
