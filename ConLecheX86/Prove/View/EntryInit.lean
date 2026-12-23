import ConLecheX86.Prove.View.EntryMore
import ConLecheX86.Prove.View.EntryCells
import ConLecheX86.Prove.View.EntryLogs
import ConLecheX86.Prove.View.InitKeptOK

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept
open ConLecheX86.Link ConLecheX86.Link.Kept
open ConLecheX86.Model.Layout
open ConLecheX86.Prove.F0.Layout

namespace ConLecheX86.Prove.View

/-! ## What the initial state settles -/

/-- An empty X-record map answers nothing. -/
theorem empty_xrec (key : Handle) : (∅ : Std.HashMap Handle XRec)[key]? = none := by simp

/-! ## `KeptMore` at the entry -/

variable [XHost]

end ConLecheX86.Prove.View
