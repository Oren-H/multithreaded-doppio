import ConLecheX86.Prove.F9.ResolveC
import ConLecheX86.Prove.F9.UcTopSpec
import ConLecheX86.Prove.F11.FamForm
import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.View.HFacts

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept
open ConLecheX86.Prove.Walk (aWords StampsLe)
open ConLecheX86.Prove.View

namespace ConLecheX86.Prove.F9.Uc

/-- **Slot 24 holds `sorryAx`'s name** (`HSorry`), from `hOKW` at `.sorryAxName` (`idx = 24`). -/
theorem hsorry_of_hOKW {fe : EnvV} {st : Store} {hs : List (BitVec 32)} (h : hOKW fe st hs) :
    HSorry hs fe.wk := by
  refine ⟨?_, (h.wk .sorryAxName).2⟩
  have h24 : 24 < hs.length := (h.wk .sorryAxName).1
  omega

end ConLecheX86.Prove.F9.Uc
