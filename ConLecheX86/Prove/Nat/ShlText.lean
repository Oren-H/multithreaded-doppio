import ConLecheX86.Prove.Nat.Shl
import ConLecheX86.Prove.Nat.ShlCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.Nat.Shl

/-- **`nat_shl` meets `natShlC`.** The code the reader reads from the pinned text of `nat_shl`, placed anywhere in any host program, meets the contract: for every input, every
caller's frame and return address, the call returns with the System V registers kept and `rax`, `out` as
`ShlResult` says (`Nat.shiftLeft` through `natOfWords`, or NOFIT exactly when the buffer is too short), nothing
outside `out[0, la + s/64 + 1)` changed. -/
theorem nat_shl_meets [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Nat4.fn.nat_shl k) :
    natShlC.Meets 0 (Kraken.Labels.label! "nat_shl") :=
  nat_shl_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.Nat.Shl
