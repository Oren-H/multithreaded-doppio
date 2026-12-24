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
    (fun fe σ _ x => CoreOK fe σ x) (fun _ _ _ φ v _ _ φ' => v.isSome = true → φ' + 262144 ≤ φ) (fun x fe e => wmCoreHF2 L (coreP K C n fe e x) x.b x.L x.args x.i) m

/-! ## The second start: one closed word out of the state -/

/-- The arguments of `wm_core` where `whnf_core` jumps to it: the term, the bound of the free variables, the rank above which a definition is unfolded. -/
structure Co1 where
  b : Handle
  d : Nat
  rank : Nat

/-- The same call with its one argument in an array at `p`. -/
def Co1.co (x : Co1) (p : BitVec 64) : CoA := { b := x.b, L := 0, p := p, args := [x.b], i := 1, d := x.d, rank := x.rank }

def Co1.regs (_ : RState) (x : Co1) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.b ∧ t.regs.rsi.toBitVec = t.regs.r14.toBitVec + 3712#64 ∧ t.regs.rdx.toBitVec.toNat = 1 ∧ t.regs.rcx.toBitVec.toNat = 1 ∧
    t.regs.r8.toBitVec.toNat = x.d ∧ t.regs.r10.toBitVec.toNat = x.rank ∧ t.regs.r11.toBitVec.toNat = 0

/-- What `wm_core` says of one closed term, beside its memory at the start. -/
noncomputable def wmCore1Q (hs : W.Stk) (nc n m : Nat) : Contract (KArgs (KView.withEnv W) Co1) :=
  rmCQ (KView.withEnv W) { regs := Co1.regs, res := resOH, need := nc } (fun _ σ _ x => LiveE σ.store x.b ∧ σ.store.lbr x.b = 0)
    (fun _ _ img φ v _ _ φ' => (v.isSome = true → φ' + 262144 ≤ φ) ∧ ((hs.stk img).top.toNat + 24880 ≤ (hs.stk img).lim.toNat → v.isSome = true))
    (fun x fe e => wmCoreHF2 L (coreP K C n fe e (x.co 0#64)) x.b 0 [x.b] 1) m

/-- **The contract of `wm_core` for one closed term** that lies in the state's word at `S + 3712`: the image's cells but the eight bytes there, the word, the four bytes behind it. The machine
reads the word once; behind its first loop the eight bytes are the state's again. It answers whenever the explicit stack has room for a run's area. -/
noncomputable def wmCore1C (hs : W.Stk) (nc n m : Nat) : Contract (KArgs (KView.withEnv W) Co1) :=
  { wmCore1Q L W K C hs nc n m with
    pre := fun a t => hs.kScr a.S a.B a.x ∗ ((a.S + 3712#64) ↦₃₂ BitVec.ofNat 32 a.a.b) ∗ memRegion (a.S + 3716#64) 4 ∗ KnotWords a.S a.lim a.φ a.e ∗
      memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat) }

end ConLecheX86.F2.Prove.Head
