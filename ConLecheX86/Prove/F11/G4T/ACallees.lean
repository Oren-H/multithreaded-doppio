import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.Prove.F11.G4T.MinorSlotSpec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4T.ACallees

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s)

variable (T : TierI)

/-! ## `ib_target_pi_doms_with` -/

/-- The ghost arguments of `ib_target_pi_doms_with`: the list's address `xa` and its handles `xs`, the term `e`. -/
structure PdArgs where
  xa : BitVec 64
  xs : List Handle
  e : Handle

/-- `rdi` xs, `rsi` n = `|xs|` (zero-extended), `rdx` e (a live node, zero-extended); every `x ∈ xs` a live node;
`4 n < 2^62`. -/
def PdArgs.regs (σ : RState) (x : PdArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.xa ∧ t.regs.rsi.toBitVec.toNat = x.xs.length ∧ t.regs.rdx.toBitVec.toNat = x.e ∧
    LiveE σ.store x.e ∧ (∀ h ∈ x.xs, LiveE σ.store h) ∧ 4 * x.xs.length < 2 ^ 62

/-- The answer: `rax` = 1 on `some ds`, `rax = 0` and `rdx = 0` on
`none`. -/
def pdRes (v : Option (List Handle)) (σ' : RState) (s : MachineData) : Prop :=
  match v with
  | none => s.regs.rax.toBitVec = 0#64 ∧ s.regs.rdx.toBitVec = 0#64
  | some ds => s.regs.rax.toBitVec = 1#64 ∧ ∀ d ∈ ds, LiveE σ'.store d

/-- The room's new bytes: on `some ds` the W_IB list of `ds` at `rdx = rt` (u32, in order), then the rounding of
`4 n` up to 8 (`rt' = rt + round8 (4 n)`); on `none` nothing (`rt' = rt`). -/
def pdOut (x : PdArgs) (v : Option (List Handle)) (s : MachineData) (rt rt' : BitVec 64) : SepProp :=
  match v with
  | none => ⌜rt' = rt⌝
  | some ds => ⌜s.regs.rdx.toBitVec = rt ∧ rt'.toNat = rt.toNat + round8 (4 * x.xs.length) ∧
      ∀ d ∈ ds, d < 2 ^ 32⌝ ∗
    (IbList rt (u32s ds) ∗ memRegion (rt + BitVec.ofNat 64 (4 * ds.length)) (round8 (4 * x.xs.length) - 4 * ds.length))

/-- **The contract of `ib_target_pi_doms_with`** in the F11 form (stack `nd`): `targetPiDomsWith xs e` at the
tier's context, the list `xs` lent read-only (`HsRO`, its access facts inside). -/
def piDomsC [XHost] (nd : Nat) : Contract (IArgs T PdArgs) :=
  ibC T { regs := PdArgs.regs, res := pdRes, xcells := fun x => HsRO x.xa x.xs, out := pdOut, need := nd }
    (fun x _ => @targetPiDomsWith RState T.I x.xs x.e)

/-! ## `ib_tmaj_at` -/

/-- The ghost arguments of `ib_tmaj_at`: the MS's address, the classes `ms`, the class `c`. -/
structure TaArgs where
  msa : BitVec 64
  ms : List TargetMajor
  c : Nat

/-- `rdi` MS, `rsi` n = `|ms|`, `rdx` c (both compared as 64-bit numbers); `n`, `c` below `2^32`; the MS does
not wrap. -/
def TaArgs.regs (_ : RState) (x : TaArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.msa ∧ t.regs.rsi.toBitVec.toNat = x.ms.length ∧ t.regs.rdx.toBitVec.toNat = x.c ∧
    x.ms.length < 2 ^ 32 ∧ x.c < 2 ^ 32

def DefaultTm (M : TargetMajor) (tm : List (BitVec 64)) : Prop :=
  TmOK M tm ∧ tmDs tm = 0#64 ∧ tmCtors tm = 0#64 ∧ tmNfs tm = 0#64 ∧ tmPfvs tm = 0#64

def taOut (x : TaArgs) (v : TargetMajor) (s : MachineData) (rt rt' : BitVec 64) : SepProp :=
  if x.c < x.ms.length then ⌜s.regs.rax.toBitVec = x.msa + BitVec.ofNat 64 (64 * x.c) ∧ rt' = rt⌝
  else ∃∗ tm : List (BitVec 64), ⌜s.regs.rax.toBitVec = rt ∧ rt'.toNat = rt.toNat + 64 ∧ DefaultTm v tm⌝ ∗
    (rt ↦₆₄* tm)

/-- **The contract of `ib_tmaj_at`** in the F11 form (stack `nd`): `targetMajorAt ms c` at the tier's context. -/
def tmajAtC [XHost] (nd : Nat) : Contract (IArgs T TaArgs) :=
  ibC T { regs := TaArgs.regs, res := fun _ _ _ => True, out := taOut, need := nd }
    (fun x _ => @targetMajorAt RState T.I x.ms x.c)

end ConLecheX86.Prove.F11.G4T.ACallees
