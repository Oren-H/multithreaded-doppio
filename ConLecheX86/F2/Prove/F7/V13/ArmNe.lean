import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.DefeqArms

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.V13
open_if_ns ConLecheX86.Prove

/-- The arguments of an arm `(a, b, d)` whose two sides are different handles. -/
abbrev sigNe : ConLecheX86.Prove.F7.KSig HHD Bool :=
  { regs := fun σ x t => HHD.regs σ x t ∧ x.a ≠ x.b, res := resB }

/-- The same arguments with an answer that can be `none` (`eax = 2`). -/
abbrev sigNeOB : ConLecheX86.Prove.F7.KSig HHD (Option Bool) :=
  { regs := fun σ x t => HHD.regs σ x t ∧ x.a ≠ x.b, res := resOB }

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **An arm `(a, b, d) → Bool` at rank `n` for two different sides** over the model function `f eager k fe d a b`, with
`k = K fe n e`. The bound on `S_FUEL` is the rank, and below the loops' rounds `fuelTop`: `defeq` has taken a unit before the call. -/
abbrev armNeC (f : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool) (n : Nat) : Contract (KArgs V HHD) :=
  rmC V sigNe (fun x fe e => f e (K fe n e) fe x.d x.a x.b) (min n (fuelTop - 1))

/-- **`quick_defeq_ne(rdi a, rsi b, rdx d)`** at rank `n`: the quick rules of `quickDefEqHF2` for two different sides. -/
abbrev quickNeC (n : Nat) : Contract (KArgs V HHD) :=
  rmC V sigNeOB (fun x fe e => M3c.quickDefEqHF2 (K fe n e) x.d x.a x.b) n

end ConLecheX86.F2.Prove.F7.V13
