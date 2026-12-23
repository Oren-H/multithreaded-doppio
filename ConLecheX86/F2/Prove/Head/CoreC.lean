import ConLecheX86.F2.Prove.Head.ProjC
import ConLecheX86.F2.Prove.Head.KForm

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords LiveE resOH fuelTop cStackSlack)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

/-- The arguments of `wm_core`: the body, the constant whose levels are still to come (0: none), the address of the arguments and the arguments, how many of
them are the body's environment, the bound of the free variables, the rank above which a definition is unfolded. -/
structure CoA where
  b : Handle
  L : Handle
  p : BitVec 64
  args : List Handle
  i : Nat
  d : Nat
  rank : Nat

def CoA.regs (_ : RState) (x : CoA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.b ∧ t.regs.rsi.toBitVec = x.p ∧ t.regs.rdx.toBitVec.toNat = x.i ∧ t.regs.rcx.toBitVec.toNat = x.args.length ∧
    t.regs.r8.toBitVec.toNat = x.d ∧ t.regs.r10.toBitVec.toNat = x.rank ∧ t.regs.r11.toBitVec.toNat = x.L

/-- What `wm_core`'s caller knows of the terms. -/
structure CoreOK (fe : EnvV) (σ : RState) (x : CoA) : Prop where
  i1 : 1 ≤ x.i
  ik : x.i ≤ x.args.length
  args : ∀ h ∈ x.args, Clo σ.store h
  body : ∃ T T', σ.store.decodeE x.b = some T ∧ LvS fe σ.store x.L T T' ∧ GdS x.i T'

/-- The arguments' words. -/
def CoA.cells (x : CoA) : SepProp := X86WP.Heap.pointsToWords32 x.p (x.args.map (BitVec.ofNat 32))

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (C : EnvV → Bool → KnotH → WmFns)

/-- What the machine is given by `wm_core`: no field wanted. -/
def coreP (n : Nat) (fe : EnvV) (e : Bool) (x : CoA) : WmP :=
  { fe := fe, eager := e, k := K fe n e, C := C fe e (K fe n e), d := x.d, rank := x.rank }

/-- **The contract of `wm_core`.** -/
noncomputable def wmCoreC (nc n m : Nat) : Contract (KArgs (KView.withEnv W) CoA) :=
  rmCQ (KView.withEnv W) { regs := CoA.regs, res := resOH, xcells := CoA.cells, xacc := fun x => RdOK x.p (4 * x.args.length), need := nc }
    (fun fe σ _ x => CoreOK fe σ x) (fun _ _ _ φ v _ _ φ' => v.isSome = true → φ' + 32768 ≤ φ) (fun x fe e => wmCoreHF2 L (coreP K C n fe e x) x.b x.L x.args x.i) m

end ConLecheX86.F2.Prove.Head
