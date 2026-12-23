import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.M4b.Install
import ConLecheX86.M4b.BlockTail
import ConLecheX86.M4b.StructInstall
import ConLecheX86.M4b.StructParts
import ConLecheX86.M3b.ProjGuard
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Tbl.Contracts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11.G2
open ConLecheX86.Prove.F11.Leaf (u32s LiveNm)

namespace ConLecheX86.F2.Prove.F11.Tbl
open_if_ns ConLecheX86.Prove.F11.Tbl
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Tbl

/-! ## The table record `TQ` -/

/-! ## The RS entry `ib_rec_fire` reads -/

section Callees

variable [XHost] (T : TierI)

/-- **`ib_drop_vars(rdi n, rsi e)`**: M4b's
`exprDropVars n e`, in `ibC` (it calls makers and `inst1`); the room as it was or grown (contents any). -/
def dropVarsIC (nd : Nat) : Contract (IArgs T NE) :=
  ibC T { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.n ∧ t.regs.rsi.toBitVec.toNat = x.e ∧
            LiveE σ.store x.e,
          res := resH, need := nd }
    (fun x _ => @exprDropVarsF2 RState T.I x.n x.e)

def stripPisBodyKW (nd : Nat) : Contract (IArgs T NE) :=
  ibKW T (ConLecheX86.Prove.F11.Tbl.stripPisBodySig nd)
    (fun x _ => do
      let r ← @stripPis RState T.I x.n x.e
      pure (r.map (·.2)))
    (fun _ => True)

def flagsProjG (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.Tbl.FlA) :=
  rmC T.V { regs := fun _ x t => t.regs.rdi.toBitVec = x.pa ∧ t.regs.rsi.toBitVec.toNat = x.i ∧ FA x.R x.pa x.p ∧
              x.i < 2 ^ 32,
            res := fun v _ s => s.regs.rax.toBitVec.getLsbD 11 = v,
            xcells := fun x => ROCells x.R, xacc := fun x => ROAcc x.R, need := nd }
    (fun x _ _ => pure (x.p.flagsAt x.i).hasProjections) fuelTop

def mkProjK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.Tbl.ProjA) :=
  rmC T.V { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.T ∧ t.regs.rsi.toBitVec.toNat = x.i ∧
              t.regs.rdx.toBitVec.toNat = x.e ∧ (σ.store.decodeN x.T).isSome ∧ LiveE σ.store x.e ∧
              x.i < 2 ^ 32,
            res := resH, need := nd }
    (fun x _ _ => @internEF2 RState T.I (.proj x.T x.i x.e)) fuelTop

def instLiftK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.Tbl.ILA) :=
  rmC T.V { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.e ∧ t.regs.rsi.toBitVec = x.top ∧
              t.regs.rdx.toBitVec.toNat = x.vs.length ∧ t.regs.rcx.toBitVec.toNat = x.d ∧ LiveE σ.store x.e ∧
              (∀ h ∈ x.vs, LiveE σ.store h) ∧ 4 * x.vs.length ≤ x.top.toNat ∧ x.d < 2 ^ 32,
            res := resH,
            xcells := fun x => IbList (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (u32s x.vs),
            xacc := fun x => RdOK (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length), need := nd }
    (fun x _ _ => @instantiateLiftFastF2 RState T.I coreWalkFuel x.e x.vs.toArray x.d) fuelTop

/-- **`env_find(rdi n)`**: M4b's `fe.find? n` at the view in hand. -/
def envFindK (nd : Nat) : Contract (KArgs T.V N1) :=
  rmC T.V { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.v ∧ (σ.store.decodeN x.v).isSome,
            res := ConLecheX86.Prove.F11.Tbl.resSomeZ, need := nd }
    (fun x fe _ => @EnvV.find? RState T.I fe x.v) fuelTop

/-- **`env_find_table(rdi n)`**: M4b's `fe.findTable? n`. -/
def envFindTableK (nd : Nat) : Contract (KArgs T.V N1) :=
  rmC T.V { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.v ∧ (σ.store.decodeN x.v).isSome,
            res := ConLecheX86.Prove.F11.Tbl.resSomeZ, need := nd }
    (fun x fe _ => @EnvV.findTable? RState T.I fe x.v) fuelTop

end Callees

/-! ## The four contracts -/

section Own

variable [XHost] (T : TierI)

/-! ### `ib_struct_proj_bodies` -/

/-- **`ib_struct_proj_bodies(edi T, rsi nP, rdx nF, ecx cty, r8 dst) → eax`**: M4b's `structProjBodies T nP nF cty`;
`eax` 1 (some) / 0 (none); the bodies at `dst` (the `nF` u32 slots the caller reserved, any bytes before). -/
def spbC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Tbl.SpbA) :=
  ibWC T (ConLecheX86.Prove.F11.Tbl.spbSig nd) (fun x => memRegion x.dst (4 * x.nF))
    (fun x _ => @structProjBodiesF2 RState T.I x.T x.nP x.nF x.cty)

def spbKC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Tbl.SpbA) :=
  ibKWC T (ConLecheX86.Prove.F11.Tbl.spbSig nd) (fun x => memRegion x.dst (4 * x.nF))
    (fun x _ => @structProjBodiesF2 RState T.I x.T x.nP x.nF x.cty) (fun _ => True)

/-! ### `ib_block_tables` -/

/-- **`ib_block_tables(rdi p0) → rax`**: M4b's `blockTables p0 p0.projMembers`; `rax` = `0` at
`none`, at `some ts` the table record (`TQAt`) at the room's old top. `FA` is what `ib_flags_at` reads of the
SHAPE. -/
def blockTablesC (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) : Contract (IArgs T ShA) :=
  ibC T (ConLecheX86.Prove.F11.Tbl.btSig FA nd) (fun x _ => @blockTablesF2 RState T.I x.p x.p.projMembers)

/-- **`ib_block_tables` in the keep form**: `blockTablesC` whose post also says the environment's image is kept (`x'.env = a.x.env`) - the function
pushes no overlay entry, so its caller can carry a CREC address read off the image across the call. The plain form
follows from it (`ibKW.toC`), so one proof serves both kinds of caller. -/
def blockTablesKW (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) : Contract (IArgs T ShA) :=
  ibKW T (ConLecheX86.Prove.F11.Tbl.btSig FA nd) (fun x _ => @blockTablesF2 RState T.I x.p x.p.projMembers) (fun _ => True)

/-! ### `ib_check_tables` -/

def checkTablesC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Tbl.CtA) :=
  ibC T (ConLecheX86.Prove.F11.Tbl.ctSig nd) (fun x fe => @checkBlockTablesF2 RState T.I fe x.ts)

/-! ### `ib_rec_fire` -/

/-- **`ib_rec_fire(rdi p, rsi R) → rax`**: M4b's `recFire p rc`; `rax` = `0` at `.plain`, at
`.nested lvls ps` the FIRE record made at the room's old top. -/
def recFireC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Tbl.RfA) :=
  ibC T (ConLecheX86.Prove.F11.Tbl.rfSig nd) (fun x _ => @recFireF2 RState T.I x.p x.rc)

end Own

end ConLecheX86.F2.Prove.F11.Tbl
