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

end ConLecheX86.Prove.F11.G4T.ACallees
