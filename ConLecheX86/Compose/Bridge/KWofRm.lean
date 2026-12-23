import ConLecheX86.Prove.F11.TierKeep
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F11.Iota.PartsOfForms
import X86WP.Tactic
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Compose.Bridge.B70

variable [XHost]

/-- **The knot signature of an F11 signature**: the same argument registers, return registers, handed-over cells
and their access facts, and the same `need`. (`ISig`'s `out` and `view` have no counterpart on the knot cycle: a
function on the cycle writes no record into the W_IB room and returns the caller's view.) -/
def kSig {α β : Type} (sig : ISig α β) : KSig α β where
  regs := sig.regs
  res := sig.res
  xcells := sig.xcells
  xacc := sig.xacc
  need := sig.need

def dvSig (nd : Nat) : ISig ConLecheX86.Prove.F11.NE Handle where
  regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.n ∧ t.regs.rsi.toBitVec.toNat = x.e ∧
    LiveE σ.store x.e
  res := resH
  need := nd

end ConLecheX86.Compose.Bridge.B70
