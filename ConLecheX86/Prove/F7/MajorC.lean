import ConLecheX86.Prove.F7.G7aSpec
import ConLecheX86.Prove.F7.IotaB

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName BufOK BufCells BufAcc hs)

namespace ConLecheX86.Prove.F7

/-! ## The arguments -/

/-- `iota_rec(rdi R, rsi base, rdx us, rcx args, r8 nargs, r9 d)`: the recursor's CREC `R` with its list base, the
const's level list `us`, the spine's arguments (`nargs` u32 handles at `args`, read only); ghosts: the recursor's
name `c` and record. -/
structure IRA where
  R : BitVec 64
  base : BitVec 64
  us : Handle
  buf : BitVec 64
  vs : List (BitVec 32)
  d : Nat
  c : Handle
  cv : CValH
  mI : Nat
  rP : Nat
  isK : Bool
  rules : List RecRuleH

/-! ## The answer of the major's functions -/

/-! ## The caller's facts about the image -/

section Facts

variable [XHost] (W : KView)

end Facts

/-! ## The contracts -/

section LitMajor

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

end LitMajor

section Contracts

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

end Contracts

end ConLecheX86.Prove.F7
