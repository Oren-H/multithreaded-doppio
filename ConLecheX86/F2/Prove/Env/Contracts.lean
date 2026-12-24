import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.Kept.PairBound
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Contracts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Env
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Env

/-- The ghost values of a lookup: the store and its image, the environment view and its image, the name handle
`n` (`rdi`), the field index `i` (`rsi`, env_find_proj only), the fuel `f` at the entry. -/
structure FindArgs where
  st : Store
  V : EnvV
  img : StoreImg2
  e : ConLecheX86.Prove.Env.EnvImg
  n : Handle
  i : Nat := 0
  f : Nat := 0

section Contracts
variable [XHost]

/-- What every lookup is handed: the store's and the environment's images stand for `st` and `V`, `n` is a name
node, `rdi = n`. -/
def FindPre (x : FindArgs) (t : MachineData) : Prop :=
  StoreImgOK2 x.st x.img ∧ EnvRep x.st x.V x.img x.e ∧ (∃ v, x.st.node? x.n = some (.n v)) ∧
    t.regs.rdi.toBitVec.toNat = x.n

/-- **The contract of `env_find`** (`rdi` = a name handle): `rax` = the CREC of `findV st V n` and `rdx` its list
base, or both 0; `rdi`, `r9`, `r10`, `r11` kept; memory unchanged but `S_FUEL`, which only decreases. -/
def envFindC : Contract FindArgs where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ ConLecheX86.Prove.Env.EnvCells t.regs.r14.toBitVec x.e ∗
    ConLecheX86.Prove.Env.FuelCell t.regs.r14.toBitVec x.f
  args x t := FindPre x t ∧ x.f < 2 ^ 64
  post x t _ := ∃∗ f' : Nat, ⌜f' ≤ x.f⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ ConLecheX86.Prove.Env.EnvCells t.regs.r14.toBitVec x.e ∗
      ConLecheX86.Prove.Env.FuelCell t.regs.r14.toBitVec f')
  res x t s := (match x.V.findV x.st x.n with
      | none => s.regs.rax.toBitVec = 0#64 ∧ s.regs.rdx.toBitVec = 0#64
      | some c => ConLecheX86.Prove.Env.CRecAt x.e c s.regs.rax.toBitVec s.regs.rdx.toBitVec) ∧
    s.regs.rdi = t.regs.rdi ∧ s.regs.r9 = t.regs.r9 ∧ s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ ConLecheX86.Prove.Env.EnvAcc x.e

def envFindTableC : Contract FindArgs where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ ConLecheX86.Prove.Env.EnvCells t.regs.r14.toBitVec x.e
  args x t := FindPre x t
  post x t _ := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ ConLecheX86.Prove.Env.EnvCells t.regs.r14.toBitVec x.e
  res x t s := match x.V.findTableV x.st x.n with
    | none => s.regs.rax.toBitVec = 0#64 ∧ s.regs.rdx.toBitVec = 0#64 ∧ s.regs.rcx.toBitVec = 0#64
    | some tb => ConLecheX86.Prove.Env.TableAt x.e tb s.regs.rax.toBitVec s.regs.rdx.toBitVec s.regs.rcx.toBitVec ∧
        ∃ o c, s.regs.rdx.toBitVec = x.e.eb + BitVec.ofNat 64 (8 * o) ∧ ConLecheX86.Prove.Env.CRecOK x.e.ews x.e.et o c ∧
          x.V.findV x.st x.n = some c
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ ConLecheX86.Prove.Env.EnvAcc x.e

/-- **The contract of `env_find_proj`** (`rdi` = T, `rsi` = i as a 64-bit number): as `env_find_table` when
`findProjV st V T i` is some entry (then it is the table's entry `i`, `i < numFields`), all three 0 when it is
none. Writes nothing. As for `env_find_table`, the IND CREC at `rdx` is `V.findV st T`. -/
def envFindProjC : Contract FindArgs where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ ConLecheX86.Prove.Env.EnvCells t.regs.r14.toBitVec x.e
  args x t := FindPre x t ∧ t.regs.rsi.toBitVec.toNat = x.i
  post x t _ := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ ConLecheX86.Prove.Env.EnvCells t.regs.r14.toBitVec x.e
  res x t s := match x.V.findProjV x.st x.n x.i with
    | none => s.regs.rax.toBitVec = 0#64 ∧ s.regs.rdx.toBitVec = 0#64 ∧ s.regs.rcx.toBitVec = 0#64
    | some en => ∃ tb, x.V.findTableV x.st x.n = some tb ∧ x.i < tb.numFields ∧ en = tb.entryH x.i ∧
        ConLecheX86.Prove.Env.TableAt x.e tb s.regs.rax.toBitVec s.regs.rdx.toBitVec s.regs.rcx.toBitVec ∧
        ∃ o c, s.regs.rdx.toBitVec = x.e.eb + BitVec.ofNat 64 (8 * o) ∧ ConLecheX86.Prove.Env.CRecOK x.e.ews x.e.et o c ∧
          x.V.findV x.st x.n = some c
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ ConLecheX86.Prove.Env.EnvAcc x.e

structure PushArgs where
  st : Store
  V : EnvV
  img : StoreImg2
  e : ConLecheX86.Prove.Env.EnvImg
  c : CInfoH
  o : Nat
  f : Nat
  g : Nat
  r : Nat
  p : Nat

def ovlPushC : Contract PushArgs where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ ConLecheX86.Prove.Env.EnvCells t.regs.r14.toBitVec x.e ∗
    ConLecheX86.Prove.Env.FuelCell t.regs.r14.toBitVec x.f ∗ ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.g) ∗
    ((t.regs.r14.toBitVec + 3856#64) ↦₃₂ BitVec.ofNat 32 x.r) ∗ ((t.regs.r14.toBitVec + 3860#64) ↦₃₂ BitVec.ofNat 32 x.p)
  args x t := StoreImgOK2 x.st x.img ∧ EnvRep x.st x.V x.img x.e ∧ ConLecheX86.Prove.Env.CRecOK x.e.rws x.e.rt x.o x.c ∧
    (∃ v, x.st.node? x.c.cv.name = some (.n v)) ∧
    t.regs.rdi.toBitVec = x.e.rb + BitVec.ofNat 64 (8 * x.o) ∧ x.f < 2 ^ 64
  post x t _ := ∃∗ e' : ConLecheX86.Prove.Env.EnvImg, ∃∗ f' : Nat,
    ⌜EnvRep x.st (x.V.pushOvl x.c) x.img e' ∧ ConLecheX86.Prove.Env.EnvGeom x.e e' ∧ f' ≤ x.f ∧
      e'.ews = x.e.ews ∧ e'.et = x.e.et ∧ e'.off = x.e.off ∧ e'.rws = x.e.rws ∧ e'.rt = x.e.rt ∧
      x.g % 2 ^ 32 < 2 ^ 28 ∧ x.p % 2 ^ 32 < 2 ^ 31⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ ConLecheX86.Prove.Env.EnvCells t.regs.r14.toBitVec e' ∗
      ConLecheX86.Prove.Env.FuelCell t.regs.r14.toBitVec f' ∗ ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 (x.g + 1)) ∗
      ((t.regs.r14.toBitVec + 3856#64) ↦₃₂ BitVec.ofNat 32 ConLecheX86.F2.Prove.Kept.PairHome.hBound) ∗ ((t.regs.r14.toBitVec + 3860#64) ↦₃₂ BitVec.ofNat 32 (x.p + 1)))
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ ConLecheX86.Prove.Env.EnvAcc x.e

/-- The ghost values of `ovl_pop_to`: the store and images, the view, the count `k` (`rdi`), the generation `g`
(the `u32` at `S + 528`), the pairs' second home's room `r` and number `p` (the `u32`s at `S + 3856` and `S + 3860`). -/
structure PopArgs where
  st : Store
  V : EnvV
  img : StoreImg2
  e : ConLecheX86.Prove.Env.EnvImg
  k : Nat
  g : Nat
  r : Nat
  p : Nat

/-- **The contract of `ovl_pop_to`** (`rdi` = k as a 64-bit number): the view of `popOvlTo V k`, the image
`popImg e k`. The generation cell `S + 528` (`u32`, ghost `g`) is the contract's own: `g + 1` in the
post when the call pops (`k < N`, `addl $1, 528(%r14)`), `g` otherwise. The pairs' number and room go with it: `p + 1` and the bound `PairHome.hBound` when
the call pops, as they were otherwise. -/
def ovlPopToC : Contract PopArgs where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ ConLecheX86.Prove.Env.EnvCells t.regs.r14.toBitVec x.e ∗
    ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.g) ∗
    ((t.regs.r14.toBitVec + 3856#64) ↦₃₂ BitVec.ofNat 32 x.r) ∗ ((t.regs.r14.toBitVec + 3860#64) ↦₃₂ BitVec.ofNat 32 x.p)
  args x t := StoreImgOK2 x.st x.img ∧ EnvRep x.st x.V x.img x.e ∧ t.regs.rdi.toBitVec.toNat = x.k
  post x t _ := ⌜EnvRep x.st (x.V.popOvlTo x.k) x.img (ConLecheX86.Prove.Env.popImg x.e x.k)⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ ConLecheX86.Prove.Env.EnvCells t.regs.r14.toBitVec (ConLecheX86.Prove.Env.popImg x.e x.k) ∗
      ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 (if x.k < x.e.n then x.g + 1 else x.g)) ∗
      ((t.regs.r14.toBitVec + 3856#64) ↦₃₂ BitVec.ofNat 32 (if x.k < x.e.n then ConLecheX86.F2.Prove.Kept.PairHome.hBound else x.r)) ∗ ((t.regs.r14.toBitVec + 3860#64) ↦₃₂ BitVec.ofNat 32 (if x.k < x.e.n then x.p + 1 else x.p)))
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ ConLecheX86.Prove.Env.EnvAcc x.e

end Contracts

end ConLecheX86.F2.Prove.Env
