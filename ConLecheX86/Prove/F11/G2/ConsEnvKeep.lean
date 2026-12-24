import ConLecheX86.Prove.F11.G2.EnvForms
import ConLecheX86.Prove.F11.Nest.EnvKeep
import ConLecheX86.Prove.F11.Nest.EForm

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Leaf
open ConLecheX86.Prove.Env (EnvImg EnvGeom)
open ConLecheX86.Prove.F11.Nest (EnvPfxKeep)

namespace ConLecheX86.Prove.F11.G2

variable (T : TierI) [XHost]

/-! ## The bridge from a native post -/

/-- **The prefix is kept by a call that only appends**: the bases stay, the tops do not go down, and the words
below the old tops are untouched - the form a maker of records in the area has (it writes at or above the old
top). -/
theorem envPfxKeep_of_append {e e' : EnvImg} (heb : e'.eb = e.eb) (het : e.et ≤ e'.et)
    (hews : ∀ i, i < e.et → e'.ews.getD i 0 = e.ews.getD i 0) (hrb : e'.rb = e.rb) (hrt : e.rt ≤ e'.rt)
    (hrws : ∀ i, i < e.rt → e'.rws.getD i 0 = e.rws.getD i 0) :
    EnvPfxKeep e e' := ⟨heb, het, hews, hrb, hrt, hrws⟩

/-! ## The row's contract, with the exit fact -/

/-! ## The two writing callees, with the conjunct they must carry -/

end ConLecheX86.Prove.F11.G2
