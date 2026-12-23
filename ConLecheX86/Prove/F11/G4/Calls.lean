import ConLecheX86.Prove.F11.StreamForm
import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.Prove.F11.GenView
import ConLecheX86.Prove.F11.G4Callees
import ConLecheX86.Prove.F11.G4T.ACallees

import ConLecheX86.Prove.F11.G4T.NSpec
import ConLecheX86.Prove.F11.DreadSpec
import ConLecheX86.Prove.F11.ReplacePure
import ConLecheX86.M4b.GenRec
import ConLecheX86.M4b.Positivity
import ConLecheX86.M4b.StructParts
import ConLecheX86.M4b.RecCheck
import ConLecheX86.M4b.ClassRead
import ConLecheX86.M3a.RedBase

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4

open ConLecheX86.Prove.F11

/-! ## Answers -/

/-- No argument registers. -/
def noRegs (_ : RState) (_ : Unit) (_ : MachineData) : Prop := True

def resLv (v : Handle) (σ' : RState) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = v ∧ (σ'.store.decodeL v).isSome

def resNm (v : Handle) (σ' : RState) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = v ∧ (σ'.store.decodeN v).isSome

def resLs (v : Handle) (σ' : RState) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = v ∧ (σ'.store.decodeLs v).isSome

/-- A number answer: `rax` the number. -/
def resNat (v : Nat) (_ : RState) (s : MachineData) : Prop := s.regs.rax.toBitVec.toNat = v

/-- `env_find`'s answer: `rax` is 0 exactly when the name is not found. -/
def resFound (v : Option CInfoH) (_ : RState) (s : MachineData) : Prop :=
  match v with
  | none => s.regs.rax.toBitVec = 0#64
  | some _ => s.regs.rax.toBitVec ≠ 0#64

/-- No register answer (the result is written to memory). -/
def resNone {β : Type} (_ : β) (_ : RState) (_ : MachineData) : Prop := True

/-- A strip's answer (`ib_strip_lams`): `rax` the body (0 = none), each domain a live node. -/
def resStrip (v : Option (List Handle × Handle)) (σ' : RState) (s : MachineData) : Prop :=
  match v with
  | none => s.regs.rax.toBitVec.toNat = 0
  | some (ds, b) => s.regs.rax.toBitVec.toNat = b ∧ LiveE σ'.store b ∧ ∀ d ∈ ds, LiveE σ'.store d

/-! ## Arguments -/

/-- `(rdi u)`: one level handle (`st_mk_sort`). -/
structure U1 where
  u : Handle

def U1.regs (σ : RState) (x : U1) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.u ∧ (σ.store.decodeL x.u).isSome

/-- `st_mk_llist(rdi ptr, rsi k)`: the `k` u32 level handles at `ptr`. -/
structure LlA where
  ptr : BitVec 64
  us : List Handle

def LlA.regs (σ : RState) (x : LlA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.ptr ∧ t.regs.rsi.toBitVec.toNat = x.us.length ∧ ∀ u ∈ x.us, (σ.store.decodeL u).isSome

structure AnA where
  f : Handle
  base : BitVec 64
  i : Nat
  cs : List Handle

def AnA.regs (σ : RState) (x : AnA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.f ∧ t.regs.rsi.toBitVec = x.base ∧ t.regs.rdx.toBitVec.toNat = x.i ∧
    x.cs.length = t.regs.rcx.toBitVec.toNat - t.regs.rdx.toBitVec.toNat ∧
      LiveE σ.store x.f ∧ ∀ c ∈ x.cs, LiveE σ.store c

/-- `abs_range(rdi e, rsi d, rdx k, rcx c)`. -/
structure ArA where
  e : Handle
  d : Nat
  k : Nat
  c : Nat

def ArA.regs (σ : RState) (x : ArA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.e ∧ t.regs.rsi.toBitVec.toNat = x.d ∧ t.regs.rdx.toBitVec.toNat = x.k ∧
    t.regs.rcx.toBitVec.toNat = x.c ∧ LiveE σ.store x.e

/-- `lit_shape_ok(rdi name, rsi lps, rdx type)`: the name, the counted level-parameter list at `lA`, the type. -/
structure LsA where
  n : Handle
  lA : BitVec 64
  lps : List Handle
  ty : Handle

def LsA.regs (σ : RState) (x : LsA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.n ∧ t.regs.rsi.toBitVec = x.lA ∧ t.regs.rdx.toBitVec.toNat = x.ty ∧
    (σ.store.decodeN x.n).isSome ∧ LiveE σ.store x.ty ∧
    (σ.store.decNs x.lps).isSome

/-- `env_find(rdi n)`: a name handle. -/
structure NmA where
  n : Handle

def NmA.regs (σ : RState) (x : NmA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.n ∧ (σ.store.decodeN x.n).isSome

/-- `spine_fill(rdi e, rsi buf, rdx k)`: the term, the buffer, the argument count. -/
structure SfA where
  e : Handle
  buf : BitVec 64
  k : Nat

def SfA.regs (σ : RState) (x : SfA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.e ∧ t.regs.rsi.toBitVec = x.buf ∧ t.regs.rdx.toBitVec.toNat = x.k ∧
    LiveE σ.store x.e ∧ Red.numArgsS σ.store x.e 0 = some x.k ∧ x.buf.toNat + 4 * x.k ≤ 2 ^ 64

/-- `ib_inst_pis_with(rdi p, rsi n, rdx e)`: the `n` u32 arguments at `pA`, the term. -/
structure IpA where
  pA : BitVec 64
  args : List Handle
  e : Handle

def IpA.regs (σ : RState) (x : IpA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.pA ∧ t.regs.rsi.toBitVec.toNat = x.args.length ∧ t.regs.rdx.toBitVec.toNat = x.e ∧
    LiveE σ.store x.e ∧ ∀ a ∈ x.args, LiveE σ.store a

/-- `ib_close_tele(rdi L, rsi n, rdx i, ecx body)`: the `n` u32 domains at `lA`, the first index, the body. -/
structure CtA where
  lA : BitVec 64
  bs : List Handle
  i : Nat
  body : Handle

def CtA.regs (σ : RState) (x : CtA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.lA ∧ t.regs.rsi.toBitVec.toNat = x.bs.length ∧ t.regs.rdx.toBitVec.toNat = x.i ∧
    t.regs.rcx.toBitVec.toNat = x.body ∧ x.bs.length < 2 ^ 32 ∧ LiveE σ.store x.body ∧
    ∀ b ∈ x.bs, LiveE σ.store b

/-- `ib_param_levels(rdi A)`: the counted level-parameter list at `lA`. -/
structure PlA where
  lA : BitVec 64
  lps : List Handle

def PlA.regs (σ : RState) (x : PlA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.lA ∧ ∀ n ∈ x.lps, (σ.store.decodeN n).isSome

/-- `ib_strip_lams(rdi n, rsi e)`. -/
structure SlA where
  n : Nat
  e : Handle

def SlA.regs (σ : RState) (x : SlA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.n ∧ t.regs.rsi.toBitVec.toNat = x.e ∧ LiveE σ.store x.e

structure NnA where
  pA : BitVec 64
  names : List Handle

def NnA.regs (_ : RState) (x : NnA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.pA ∧ t.regs.rsi.toBitVec.toNat = x.names.length ∧ x.names.length < 2 ^ 32

structure MaA where
  pA : BitVec 64
  names : List Handle
  e : Handle

def MaA.regs (σ : RState) (x : MaA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.pA ∧ t.regs.rsi.toBitVec.toNat = x.names.length ∧ t.regs.rdx.toBitVec.toNat = x.e ∧
    LiveE σ.store x.e ∧ x.names.length < 2 ^ 32

structure RfA where
  mA : BitVec 64
  mws : List (BitVec 64)
  f : FvMap
  e : Handle

def RfA.regs (σ : RState) (x : RfA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.mA ∧ t.regs.rsi.toBitVec.toNat = x.e ∧ LiveE σ.store x.e ∧
    Replace.FvMapOK σ.store x.f

/-- `ib_replace_apps(rdi p, rsi k, rdx us, rcx n, r8 e)`: the `k` u32 names at `pA`, the level list, the count,
the term (the model's `b` is 0 at every group-4 call). -/
structure RaA where
  pA : BitVec 64
  names : List Handle
  us : Handle
  n : Nat
  e : Handle

def RaA.regs (σ : RState) (x : RaA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.pA ∧ t.regs.rsi.toBitVec.toNat = x.names.length ∧ t.regs.rdx.toBitVec.toNat = x.us ∧
    t.regs.rcx.toBitVec.toNat = x.n ∧ t.regs.r8.toBitVec.toNat = x.e ∧ LiveE σ.store x.e ∧
    (σ.store.decodeLs x.us).isSome ∧ x.us < 2 ^ 32 ∧ x.n + x.names.length ≤ 2 ^ 64

section Forms

variable [XHost] (T : TierI)

/-! ## The FVMAP record, read-only -/

/-- **An FVMAP read-only at `mA`** for the maps the group-4 texts pass: `canon pfvs` (FMK_CANON = 3; A1 the pfvs
list, A2 its length; A3, A4 unread) and `keyMap ds holes` (FMK_KEY = 1; A1 ds, A2 |ds|, A3 holes, A4 |holes|), each
with its lists. The other kinds are not passed by group 4. -/
def FvmRO (mA : BitVec 64) (mws : List (BitVec 64)) : FvMap → SepProp
  | .canon pfvs => ⌜mws.length = 5 ∧ mws.getD 0 0#64 = 3#64 ∧ (mws.getD 2 0#64).toNat = pfvs.length ∧ RdOK mA 40⌝ ∗
      (mA ↦₆₄ᵣ* mws) ∗ HsRO (mws.getD 1 0#64) pfvs
  | .keyMap ds holes => ⌜mws.length = 5 ∧ mws.getD 0 0#64 = 1#64 ∧ (mws.getD 2 0#64).toNat = ds.length ∧
      (mws.getD 4 0#64).toNat = holes.length ∧ RdOK mA 40⌝ ∗
      (mA ↦₆₄ᵣ* mws) ∗ HsRO (mws.getD 1 0#64) ds ∗ HsRO (mws.getD 3 0#64) holes
  | _ => ⌜False⌝

/-! ## Knot form: makers, walks, readers -/

/-! ## ibC: F11 functions -/

/-! ## ibWC: a callee that writes its argument cells -/

end Forms

end ConLecheX86.Prove.F11.G4
