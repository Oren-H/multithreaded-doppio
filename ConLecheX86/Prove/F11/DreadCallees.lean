import ConLecheX86.Prove.F11.DreadSpec
import ConLecheX86.Prove.F7.OffCycle

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s)

namespace ConLecheX86.Prove.F11.Dread

open ConLecheX86.Prove.F11

variable (T : TierI)

/-! ## `ib_open_pis` -/

/-- The ghost arguments of `ib_open_pis`: the binder count, the telescope, the first fvar index. -/
structure OpenArgs where
  n : Nat
  e : Handle
  i : Nat

/-- `rdi` n, `rsi` e (a live node, zero-extended), `rdx` i. -/
def OpenArgs.regs (σ : RState) (x : OpenArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.n ∧ t.regs.rsi.toBitVec.toNat = x.e ∧ t.regs.rdx.toBitVec.toNat = x.i ∧
    LiveE σ.store x.e

/-- An `fvar` node of the store. -/
def FVarNode (st : Store) (h : Handle) : Prop := ∃ j ty, st.viewE? h = some (.fvar j ty)

/-- The answer of `ib_open_pis`: `rax` = 0 on none; `rax` = the residual, a live node, every fvar an `fvar` node,
on some. -/
def openRes (v : Option (List Handle × Handle)) (σ' : RState) (s : MachineData) : Prop :=
  match v with
  | none => s.regs.rax.toBitVec.toNat = 0
  | some (fvs, r) => s.regs.rax.toBitVec.toNat = r ∧ LiveE σ'.store r ∧ ∀ f ∈ fvs, FVarNode σ'.store f

/-- The room's new bytes after `ib_open_pis`. -/
def openOut (x : OpenArgs) (v : Option (List Handle × Handle)) (s : MachineData) (rt rt' : BitVec 64) :
    SepProp :=
  match v with
  | none => ⌜rt' = rt⌝
  | some (fvs, _) => ⌜s.regs.rdx.toBitVec = rt ∧ fvs.length = x.n ∧ rt'.toNat = rt.toNat + round8 (4 * x.n) ∧
      ∀ f ∈ fvs, f < 2 ^ 32⌝ ∗
    (IbList rt (u32s fvs) ∗ memRegion (rt + BitVec.ofNat 64 (4 * x.n)) (round8 (4 * x.n) - 4 * x.n))

/-! ## `inst1` (inst_rev.s) -/

end ConLecheX86.Prove.F11.Dread
