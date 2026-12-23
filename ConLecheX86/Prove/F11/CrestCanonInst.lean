import ConLecheX86.Prove.F11.CrestCanonCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Crest.Canon

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Crest

/-- A live expression handle is not `0` (under `WF`). -/
theorem live_pos {st : Store} {h : Handle} (hwf : st.WF) (hl : LiveE st h) : 1 ≤ h := by
  obtain ⟨v, hv⟩ := hl.node
  exact (handle_bounds hwf hv).1

variable [XHost] (T : TierI)

end ConLecheX86.Prove.F11.Crest.Canon
