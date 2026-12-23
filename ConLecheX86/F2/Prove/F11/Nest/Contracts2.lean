import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.Prove.F11.NestState
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Nest.Contracts2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Nest
open_if_ns ConLecheX86.Prove.F11.Nest
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest

open_if_ns ConLecheX86.F2.Prove.F11

section Contracts

variable [XHost] (T : TierI)

/-! ## `ib_nest_group_ctors` -/

def gcSig (nd : Nat) : ISig ConLecheX86.Prove.F11.Nest.GC (List (CValH × Nat)) where
  regs σ x t := t.regs.rdi.toBitVec.toNat = x.nPc ∧ t.regs.rsi.toBitVec = x.G ∧ x.grp.length < 2 ^ 61 ∧
    ∀ p ∈ x.grp, IsNameN σ.store p.1
  res v σ' _ := 24 * v.length + 8 < 2 ^ 64 ∧ ∀ c ∈ v, LiveE σ'.store c.1.type
  xcells x := GrpRO x.G x.grp
  out x v s rt rt' := ConLecheX86.F2.Prove.F11.Nest.CtsOut (ConLecheX86.F2.Prove.F11.Nest.LpsEnv x.E) rt rt'
    s.regs.rax.toBitVec v
  need := nd

def groupCtorsC (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Nest.GC) :=
  ibEC T (ConLecheX86.F2.Prove.F11.Nest.gcSig nd) (fun x fe => @nestGroupCtors RState T.I fe x.nPc (x.grp.map (·.1)) [])
    (fun a => L.img a.x.env = a.a.E) (fun a _ _ x' => x'.env = a.x.env)

/-! ## `ib_nest_inst_type` -/

/-- **`ib_nest_inst_type`**: M4b's `nestInstType mode fe ctx hi key` at `T.I`, in the `ibC` form. -/
def instTypeC (mode : ConLeche.CheckMode) (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Nest.IT) :=
  ibC T (ConLecheX86.Prove.F11.Nest.itSig nd) (fun x fe => @nestInstTypeF2 RState T.I mode fe x.ctx x.hi x.key)

/-! ## `ib_nest_grow_group` -/

/-- **`ib_nest_grow_group`**: M4b's `nestGrowGroup mode fe ctx hi us ds mates [(n, cty0)]` at `T.I`. -/
def growGroupC (mode : ConLeche.CheckMode) (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Nest.GG) :=
  ibC T (ConLecheX86.Prove.F11.Nest.ggSig nd) (fun x fe =>
    @nestGrowGroupF2 RState T.I mode fe x.ctx x.hi x.key.lvls x.key.ds x.mates [(x.key.cname, x.cty0)])

/-! ## `ib_nest_holes` -/

/-- **`ib_nest_holes`**: M4b's `nestHoles ctx` at `T.I`, in the `ibWC` form (`NC_HOLES` written). -/
def holesC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Nest.NH) :=
  ibWC T (ConLecheX86.Prove.F11.Nest.nhSig nd) (fun x => (x.C + 72#64) ↦₆₄ x.hw) (fun x _ => @nestHolesF2 RState T.I x.ctx)

/-! ## `ib_nest_frame_sorts` -/

/-- **`ib_nest_frame_sorts`**: M4b's `nestFrameSorts mode fe ctx.sort hi cs outs` at `T.I`, in the `ibC` form. -/
def frameSortsC (mode : ConLeche.CheckMode) (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Nest.FS) :=
  ibC T (ConLecheX86.Prove.F11.Nest.fsSig nd) (fun x fe => @nestFrameSortsF2 RState T.I mode fe x.ctx.sort x.hi x.cs x.outs)

def frameSortsKC (mode : ConLeche.CheckMode) (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Nest.FS) :=
  ibEC T (ConLecheX86.Prove.F11.Nest.fsSig nd) (fun x fe => @nestFrameSortsF2 RState T.I mode fe x.ctx.sort x.hi x.cs x.outs) (fun _ => True)
    (fun a _ _ x' => x'.env = a.x.env)

end Contracts

end ConLecheX86.F2.Prove.F11.Nest
