import ConLecheX86.Prove.F11.Tier
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.M4b.Shim
import ConLecheX86.Prove.F11.Records
import ConLecheX86.M4b.Positivity
import ConLecheX86.M4b.RecCheck
import ConLecheX86.M3b.ProjGuard
import ConLecheX86.Prove.F9.Words32RO

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11

/-! ## The read-only records -/

/-- Read-only chunks of memory: `(base, words)`. -/
abbrev RO := List (BitVec 64 × List (BitVec 64))

/-- The chunks' cells. -/
def ROCells : RO → SepProp
  | [] => emp
  | c :: R => (c.1 ↦₆₄ᵣ* c.2) ∗ ROCells R

/-- The chunks are readable. -/
def ROAcc [XHost] : RO → Prop
  | [] => True
  | c :: R => RdOK c.1 (8 * c.2.length) ∧ ROAcc R

/-- **A record in the chunks**: the words `rec` at `a` are a run of one chunk of `R`. -/
def InRO (R : RO) (a : BitVec 64) (rec : List (BitVec 64)) : Prop :=
  ∃ c ∈ R, ∃ o : Nat, a = c.1 + BitVec.ofNat 64 (8 * o) ∧ o + rec.length ≤ c.2.length ∧
    rec = (c.2.drop o).take rec.length

/-! ## Arguments of the callees -/

/-- `(rdi n, rsi e)`: a number and a live handle (`lift_loose`'s amount is `rsi`; see each signature). -/
structure NE where
  n : Nat
  e : Handle

/-- `(rdi e)`: one live handle. -/
structure E1 where
  e : Handle

def E1.regs (σ : RState) (x : E1) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.e ∧ LiveE σ.store x.e

/-- A level handle answer (`ensure_sort`): `rax` is the handle. -/
def resL (v : Handle) (_ : RState) (s : MachineData) : Prop := s.regs.rax.toBitVec.toNat = v

/-- No answer. -/
def resU (_ : Unit) (_ : RState) (_ : MachineData) : Prop := True

/-! ## A counted level-parameter list (all_lparams_defined's `ps`) -/

/-- The `i`-th u32 of a word list (byte `4i`). -/
def u32At (ws : List (BitVec 64)) (i : Nat) : BitVec 32 :=
  if i % 2 = 0 then lo32 ws (i / 2) else hi32 ws (i / 2)

/-- **A counted u32 list of name handles** in the words `lw`: the count at byte 0, the handles from byte 4. -/
def LpsAt (lps : List Handle) (lw : List (BitVec 64)) : Prop :=
  lw.length = (lps.length + 2) / 2 ∧ (u32At lw 0).toNat = lps.length ∧
    ∀ j (hj : j < lps.length), (u32At lw (j + 1)).toNat = lps[j]

/-- The arguments of a function that reads a counted level-parameter list at `L` (in the chunks `R`) and a term. -/
structure LpsE where
  R : RO
  L : BitVec 64
  lps : List Handle
  e : Handle

/-- A counted level-parameter list of `lps` at `L`, in the chunks. -/
def LpsIn (R : RO) (L : BitVec 64) (lps : List Handle) : Prop :=
  ∃ lw, InRO R L lw ∧ LpsAt lps lw

/-! ## The walks and makers, in the knot form at `fuelTop` -/

section Callees

variable [XHost] (T : TierI)

/-- `lift_loose(rdi e, rsi n, rdx 0)`. -/
def NE.regsLift (σ : RState) (x : NE) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.e ∧ t.regs.rsi.toBitVec.toNat = x.n ∧ t.regs.rdx.toBitVec.toNat = 0 ∧
    LiveE σ.store x.e

/-- The answer of `spine_len`: `rax` the argument count, `rdx` the head, a live node. -/
def resSpine (v : Nat × Handle) (σ' : RState) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = v.1 ∧ s.regs.rdx.toBitVec.toNat = v.2 ∧ LiveE σ'.store v.2

end Callees

structure RfeArgs where
  mA : BitVec 64
  mws : List (BitVec 64)
  e : Handle

def FvEraseMap (mws : List (BitVec 64)) : Prop := mws.length = 5 ∧ mws.getD 0 0#64 = 2#64

def RfeArgs.regs (σ : RState) (x : RfeArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.mA ∧ t.regs.rsi.toBitVec.toNat = x.e ∧ LiveE σ.store x.e ∧ FvEraseMap x.mws

def RfeArgs.cells (x : RfeArgs) : SepProp := x.mA ↦₆₄* x.mws

def RfeArgs.acc [XHost] (x : RfeArgs) : Prop := RdOK x.mA (8 * x.mws.length)

/-- `st_mk_const(rdi n, rsi us)`: a name handle and a level-list handle. -/
structure NuArgs where
  n : Handle
  us : Handle

/-- Its registers: the two handles zero-extended, a name and a level list of the store. -/
def NuArgs.regs (σ : RState) (x : NuArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.n ∧ t.regs.rsi.toBitVec.toNat = x.us ∧ (σ.store.decodeN x.n).isSome ∧
    (σ.store.decodeLs x.us).isSome

/-- `lvl_equiv(rdi u, rsi v)`: two level handles. -/
structure LuArgs where
  u : Handle
  v : Handle

/-- Its registers: the two handles zero-extended, each a level of the store. -/
def LuArgs.regs (σ : RState) (x : LuArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.u ∧ t.regs.rsi.toBitVec.toNat = x.v ∧ (σ.store.decodeL x.u).isSome ∧
    (σ.store.decodeL x.v).isSome

def ob3K : Option Bool → Nat
  | some true => 1
  | some false => 0
  | none => 2

/-- An `Option Bool` answer coded in `eax` (the low 32 bits of `rax`). -/
def resOB3K (v : Option Bool) (_ : RState) (s : MachineData) : Prop :=
  (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = ob3K v

/-- `has_loose_bvar_in(rdi d, rsi w, rdx e)`: the cutoff, the window, the term. -/
structure HlbArgs where
  d : Nat
  w : Nat
  e : Handle

def HlbArgs.regs (σ : RState) (x : HlbArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.d ∧ t.regs.rsi.toBitVec.toNat = x.w ∧ t.regs.rdx.toBitVec.toNat = x.e ∧
    LiveE σ.store x.e

/-- `ib_nest_occ(rdi names, rsi n, rdx lo, rcx hi, r8 e)`: the W_IB names list
(address and u32 handles), the window `lo, hi`, the term. -/
structure NestOccRArgs where
  nA : BitVec 64
  vs : List (BitVec 32)
  lo : Nat
  hi : Nat
  e : Handle

/-- Its registers: the list and its length, the window, the term (zero-extended, live); the list shorter than `2^60`. -/
def NestOccRArgs.regs (σ : RState) (x : NestOccRArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.nA ∧ t.regs.rsi.toBitVec.toNat = x.vs.length ∧ t.regs.rdx.toBitVec.toNat = x.lo ∧
    t.regs.rcx.toBitVec.toNat = x.hi ∧ t.regs.r8.toBitVec.toNat = x.e ∧ LiveE σ.store x.e ∧
    x.vs.length < 2 ^ 60

/-- Its argument cells: the names list, OWNED (the caller made it in W_IB), handed back unchanged. -/
def NestOccRArgs.cells (x : NestOccRArgs) : SepProp := IbList x.nA x.vs

/-- Read access to the names list. -/
def NestOccRArgs.acc [XHost] (x : NestOccRArgs) : Prop := RdOK x.nA (4 * x.vs.length)

section Part114

variable [XHost] (T : TierI)

end Part114

/-- `lvl_equiv_list(rdi us, rsi vs)`: two level-list handles. -/
structure LLArgs where
  us : Handle
  vs : Handle

/-- Its registers: the two handles zero-extended, each a level list of the store. -/
def LLArgs.regs (σ : RState) (x : LLArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.us ∧ t.regs.rsi.toBitVec.toNat = x.vs ∧
    (σ.store.decodeLs x.us).isSome ∧ (σ.store.decodeLs x.vs).isSome

def ob3 : Option Bool → Nat
  | some true => 1
  | some false => 0
  | none => 2

/-- An `Option Bool` answer coded in `eax` (the low 32 bits of `rax`). -/
def resOB3 (v : Option Bool) (_ : RState) (s : MachineData) : Prop :=
  (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = ob3 v

structure RfcArgs where
  mA : BitVec 64
  mws : List (BitVec 64)
  pfvs : List (BitVec 32)
  e : Handle

def CanonMap (mws : List (BitVec 64)) (pfvs : List (BitVec 32)) : Prop :=
  mws.length = 5 ∧ mws.getD 0 0#64 = 3#64 ∧ (mws.getD 2 0#64).toNat = pfvs.length

def RfcArgs.regs (σ : RState) (x : RfcArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.mA ∧ t.regs.rsi.toBitVec.toNat = x.e ∧ LiveE σ.store x.e ∧
    (∀ v ∈ x.pfvs, LiveE σ.store v.toNat) ∧ CanonMap x.mws x.pfvs

section CalleesMatch

variable [XHost] (T : TierI)

/-- The record and the list it names, read-only. -/
def RfcArgs.cells (x : RfcArgs) : SepProp :=
  (x.mA ↦₆₄ᵣ* x.mws) ∗ ConLecheX86.Prove.F9.pointsToWords32RO (x.mws.getD 1 0#64) x.pfvs

def RfcArgs.acc (x : RfcArgs) : Prop :=
  RdOK x.mA (8 * x.mws.length) ∧ RdOK (x.mws.getD 1 0#64) (4 * x.pfvs.length)

end CalleesMatch

/-- The UTF-8 bytes of a string, as the machine's bytes. -/
abbrev strBytes (x : String) : List (BitVec 8) := (utf8Bytes x).map UInt8.toBitVec

/-- `st_intern_str(rdi bytes, rsi len)`: the bytes' address and the string they spell. -/
structure StrA where
  p : BitVec 64
  x : String

def StrA.regs (_ : RState) (a : StrA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = a.p ∧ t.regs.rsi.toBitVec.toNat = (strBytes a.x).length

/-- `st_mk_nstr(rdi p, rsi s)`: a name handle and a string handle, both live. -/
structure NS where
  p : Handle
  s : Handle

def NS.regs (σ : RState) (a : NS) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = a.p ∧ t.regs.rsi.toBitVec.toNat = a.s ∧ (σ.store.decodeN a.p).isSome ∧
    (σ.store.decodeS a.s).isSome

def resStr (v : Handle) (σ' : RState) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = v ∧ (σ'.store.decodeS v).isSome

def resName (v : Handle) (σ' : RState) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = v ∧ (σ'.store.decodeN v).isSome

section PinsMakers

variable [XHost] (T : TierI)

end PinsMakers

end ConLecheX86.Prove.F11
