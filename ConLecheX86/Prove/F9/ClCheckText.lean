import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86Text.F0Exits

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.F9.ClCheck

open ConLecheX86.Prove.Exit (Saved ExitCells)
open ConLecheX86.Check (CallArgs ClaimAcc PureAccepts callPre bytesOf SliceOk)
open ConLecheX86.Prove.F9.Top
variable [XHost]
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F9.Decl (foldC room StackCells)

/-- The exits' placement on the host. -/
structure ExitsAt where
  kr : Nat
  kd : Nat
  ke : Nat
  hr : XInfixAt ConLecheX86.Text.F0Exits.fn.cl_reject kr
  hd : XInfixAt ConLecheX86.Text.F0Exits.fn.cl_decline kd
  he : XInfixAt ConLecheX86.Text.F0Exits.fn.cl_exhausted ke

end ConLecheX86.Prove.F9.ClCheck
