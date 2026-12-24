import ConLecheX86.Prove.Env.View
import ConLecheX86.Prove.F0.GiveUp

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.Env

/-- The fuel word `S_FUEL` at `S + 64`. -/
def FuelCell (S : BitVec 64) (f : Nat) : SepProp := (S + 64#64) ↦₆₄ BitVec.ofNat 64 f

/-- The ghost values of a lookup: the store and its image, the environment view and its image, the name handle
`n` (`rdi`), the field index `i` (`rsi`, env_find_proj only), the fuel `f` at the entry. -/
structure FindArgs where
  st : Store
  V : EnvV
  img : StoreImg
  e : EnvImg
  n : Handle
  i : Nat := 0
  f : Nat := 0

section Contracts
variable [XHost]

/-- What every lookup is handed: the store's and the environment's images stand for `st` and `V`, `n` is a name
node, `rdi = n`. -/
def FindPre (x : FindArgs) (t : MachineData) : Prop :=
  StoreImgOK x.st x.img ∧ EnvRep x.st x.V x.img x.e ∧ (∃ v, x.st.node? x.n = some (.n v)) ∧
    t.regs.rdi.toBitVec.toNat = x.n

/-- **The contract of `env_find`** (`rdi` = a name handle): `rax` = the CREC of `findV st V n` and `rdx` its list
base, or both 0; `rdi`, `r9`, `r10`, `r11` kept; memory unchanged but `S_FUEL`, which only decreases. -/
def envFindC : Contract FindArgs where
  pre x t := StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ EnvCells t.regs.r14.toBitVec x.e ∗
    FuelCell t.regs.r14.toBitVec x.f
  args x t := FindPre x t ∧ x.f < 2 ^ 64
  post x t _ := ∃∗ f' : Nat, ⌜f' ≤ x.f⌝ ∗
    (StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ EnvCells t.regs.r14.toBitVec x.e ∗
      FuelCell t.regs.r14.toBitVec f')
  res x t s := (match x.V.findV x.st x.n with
      | none => s.regs.rax.toBitVec = 0#64 ∧ s.regs.rdx.toBitVec = 0#64
      | some c => CRecAt x.e c s.regs.rax.toBitVec s.regs.rdx.toBitVec) ∧
    s.regs.rdi = t.regs.rdi ∧ s.regs.r9 = t.regs.r9 ∧ s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ EnvAcc x.e

def popImg (e : EnvImg) (k : Nat) : EnvImg :=
  { e with n := min k e.n, mws := mapAt e (min k e.n), rt := if min k e.n = 0 then 0 else e.rt }

end Contracts

end ConLecheX86.Prove.Env
