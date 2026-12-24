import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.M3a.Shared
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Infer.GuardSig
open_if_ns ConLecheX86.Prove.F7.Infer.GuardSig ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7 ConLecheX86.Prove

open ConLecheX86.Prove.F7.Infer

export ConLecheX86.F2.Prove.F5.Read (RdArgs RdCells readC hasLooseBVarInC hasLooseBVarC)

/-- `inst_list(rdi e, rsi top, rdx k, rcx d)`: `vs` in con-leche's order (`vs[0]` replaces `bvar d`), `vs[j]` the
u32 at `top - 4(j+1)`. -/
structure IL where
  e : Handle
  top : BitVec 64
  vs : List Handle
  d : Nat

def IL.regs (σ : RState) (x : IL) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.e ∧ t.regs.rsi.toBitVec = x.top ∧ t.regs.rdx.toBitVec.toNat = x.vs.length ∧
    t.regs.rcx.toBitVec.toNat = x.d ∧ LiveE σ.store x.e ∧ (∀ v ∈ x.vs, LiveE σ.store v) ∧
    4 * x.vs.length ≤ x.top.toNat

/-- The range's cells in memory order (`vs.reverse`), from `top - 4k` up. -/
def IL.cells (x : IL) : SepProp :=
  X86WP.Heap.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (x.vs.reverse.map (BitVec.ofNat 32))

section Callees

variable [XHost] (V : KView)

/-- **`inst_list`** at `fuelTop`: `instListH e vs d`, the range read and handed back unchanged. -/
def instListI (nd : Nat) : Contract (KArgs V IL) :=
  rmC V { regs := IL.regs, res := resH, xcells := IL.cells,
          xacc := fun x => RdOK (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length), need := nd }
    (fun x _ _ => instListHF2 x.e x.vs x.d) fuelTop

end Callees

section Corrected

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

def GuardC1 (g : GArg) (x : KImg (KView.withEnv W)) (fe : EnvV) (st : Store) : Prop :=
  ∃ (o : Nat) (c : CInfoH), g.C = (envOf x).eb + BitVec.ofNat 64 (8 * o) ∧
    CRecOK (envOf x).ews (envOf x).et o c ∧ fe.findV st g.tb.structName = some c

def GuardTypes (fe : EnvV) (st : Store) : Prop :=
  ∀ n c, fe.findV st n = some c → LiveE st c.cv.type

def GuardC3 (st : Store) (g : GArg) : Prop := ∃ v, st.node? g.tb.ctor = some (.n v)

def guardC2 (n : Nat) : Contract (KArgs (KView.withEnv W) GArg) :=
  { guardC W K n with
    args := fun a t => (guardC W K n).args a t ∧ GuardC1 W a.a a.x a.fe a.σ.store ∧ GuardTypes a.fe a.σ.store ∧
      GuardC3 a.σ.store a.a }

theorem guardC2_outcome {n d : Nat} {a : KArgs (KView.withEnv W) GArg} {F : SepProp} {ra : Int64} {t : MachineData}
    {st : MachineState} :
    (guardC2 W K n).Outcome d a F ra t st =
      (rmC (KView.withEnv W) { regs := GArg.regs, res := resU }
        (fun g fe e => checkProjGuardHF2 (K fe n e) fe g.D (g.tb.entryH g.i) g.us) n).Outcome d a F ra t st := rfl

end Corrected

end ConLecheX86.F2.Prove.F7.Infer.GuardSig
