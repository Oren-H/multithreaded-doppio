import ConLecheX86.Prove.F9.PinsB.Iface
import ConLecheX86.Prove.F9.PinRec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F9.Pin ConLecheX86.Prove.F9.PinsB

namespace ConLecheX86.Prove.F9.PinCrec

/-- The kind codes of the CREC's kind byte: `CK_AXIOM` 1, `CK_IND` 4, `CK_CTOR` 5, `CK_REC` 6. -/
inductive CK | ax | ind | ctor | recr
  deriving DecidableEq

/-- The code of a kind (the value of `rdx`). -/
def CK.code : CK → Nat
  | .ax => 1
  | .ind => 4
  | .ctor => 5
  | .recr => 6

structure CrecA where
  n : Handle
  N : Name
  b : Nat
  ci : ConstantInfo
  k : CK
  nP : Nat
  nF : Nat

/-- **What `pin_crec_ok` answers, in the model**: con-leche's `match fe.find? N with | some (.K cv ..) => ...`
on handles, the pin being the pinned constant's value. -/
def crecModel (st : Store) (V : EnvV) (a : CrecA) : Bool :=
  match a.k with
  | .ax => axPinH st (findN st V a.N) a.ci.toConstantVal
  | .ind => indPinH st (findN st V a.N) a.ci.toConstantVal
  | .ctor => ctorPinH st a.nP a.nF (findN st V a.N) a.ci.toConstantVal
  | .recr => recPinH st a.nP a.nF (findN st V a.N) a.ci.toConstantVal

variable [XHost]

/-- The signature: the four argument registers; 32 bytes of stack (three pushes and `env_find`'s return cell). -/
def sig : PSig CrecA where
  regs x a t := t.regs.rdi.toBitVec.toNat = a.n ∧ x.st.decodeN a.n = some a.N ∧
    t.regs.rsi.toBitVec = x.S + BitVec.ofNat 64 (8192 + 4 * a.b) ∧ (recG gH a.b = some a.ci ∧ a.ci.toConstantVal.type.hasFvar = false) ∧
    t.regs.rdx.toBitVec = BitVec.ofNat 64 a.k.code ∧
    t.regs.rcx.toBitVec = BitVec.ofNat 64 (a.nP + 2 ^ 32 * a.nF) ∧ a.nP < 2 ^ 32 ∧ a.nF < 2 ^ 32
  need := 32

/-- **The contract of `pin_crec_ok`**: `rax` = `crecModel st V a` (1 or 0); the checks' cells handed back (the
fuel word only lower, through `env_find`); give-ups `GiveUpAt` (`env_find`'s fuel). -/
def pinCrecC : Contract (CArgs CrecA) := pC sig (fun x a => some (crecModel x.st x.V a))

end ConLecheX86.Prove.F9.PinCrec
