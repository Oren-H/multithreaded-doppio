import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.M4b.Shim
import ConLecheX86.Prove.F11.Records
import ConLecheX86.M4b.Positivity
import ConLecheX86.M4b.RecCheck
import ConLecheX86.M3b.ProjGuard
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.KCallees
import ConLecheX86.F2.Models.AliasMk
import ConLecheX86.F2.Store.InternC2Core

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

/-! ## The read-only records -/

/-! ## Arguments of the callees -/

/-! ## A counted level-parameter list (all_lparams_defined's `ps`) -/

/-! ## The walks and makers, in the knot form at `fuelTop` -/

section Callees

variable [XHost] (T : TierI)

/-- **`ensure_sort(rdi e, rsi d)`**: at the ghost's tower `e`, `ensureSortK` of
the knot at `fuelTop` and tower `true` for `e = true` (the eager run writes the memo slot `whnfE` where the plain run
writes `whnfP`, so the two states differ), the tier's `ensureSort` (= `ensureSortK` of the knot at `fuelTop` and
tower `false`, `T.ensureSort_eq`) for `e = false`, the tower of every F11 call (`ensureSortKC_model_false`). -/
def ensureSortKC (nd : Nat) : Contract (KArgs T.V HD) :=
  rmC T.V { regs := HD.regs, res := ConLecheX86.Prove.F11.resL, need := nd }
    (fun x fe e => bif e then ensureSortK (T.K fe fuelTop true) x.d x.i else T.I.ensureSort fe x.d x.i) fuelTop

omit [XHost] in
/-- At the plain tower the model of `ensureSortKC` is the tier's `ensureSort`, by definition. -/
theorem ensureSortKC_model_false (x : HD) (fe : EnvV) :
    (bif false then ensureSortK (T.K fe fuelTop true) x.d x.i else T.I.ensureSort fe x.d x.i) =
      T.I.ensureSort fe x.d x.i := rfl

def allLPK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.LpsE) :=
  rmC T.V { regs := fun σ x t => t.regs.rdi.toBitVec = x.L ∧ t.regs.rsi.toBitVec.toNat = x.e ∧
              LiveE σ.store x.e ∧ ConLecheX86.Prove.F11.LpsIn x.R x.L x.lps ∧ (σ.store.decNs x.lps).isSome,
            res := resB, xcells := fun x => ConLecheX86.Prove.F11.ROCells x.R, xacc := fun x => ConLecheX86.Prove.F11.ROAcc x.R, need := nd }
    (fun x _ _ => @allLevelParamsDefined RState T.I x.lps x.e) fuelTop

/-- **`ib_walk_fuel(edi e)`**: M4b's `whnfWalkFuel e`
(`depth e + fuelSlack`) in `eax`. -/
def walkFuelK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.E1) :=
  rmC T.V { regs := ConLecheX86.Prove.F11.E1.regs, res := fun v _ s => s.regs.rax.toBitVec.toNat = v, need := nd }
    (fun x _ _ => @whnfWalkFuel RState T.I x.e) fuelTop

/-- **`consts_resolve(rdi e)`**: M4b's `constsResolveFFast fe e` at the view in hand. -/
def constsResolveK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.E1) :=
  rmC T.V { regs := ConLecheX86.Prove.F11.E1.regs, res := resB, need := nd } (fun x fe _ => @constsResolveFFastF2 RState T.I fe x.e) fuelTop

/-- **`lift_loose(rdi e, rsi n, rdx 0)`**: M4b's `liftLooseBVarsFast coreWalkFuel n 0 e`. -/
def liftLooseK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.NE) :=
  rmC T.V { regs := ConLecheX86.Prove.F11.NE.regsLift, res := resH, need := nd }
    (fun x _ _ => @liftLooseBVarsFastF2 RState T.I coreWalkFuel x.n 0 x.e) fuelTop

/-- **`st_mk_bvar(rdi i)`**: M4b's `internBVarE i`. -/
def mkBVarK (nd : Nat) : Contract (KArgs T.V N1) :=
  rmC T.V { regs := N1.regs, res := resH, need := nd } (fun x _ _ => @internBVarEF2 RState T.I x.v) fuelTop

/-- **`spine_len(rdi e)`**: M4b's `getAppArgs` count and `getAppFn` head. -/
def spineLenK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.E1) :=
  rmC T.V { regs := ConLecheX86.Prove.F11.E1.regs, res := ConLecheX86.Prove.F11.resSpine, need := nd }
    (fun x _ _ => do
      let h ← @getAppFn RState T.I coreWalkFuel x.e
      let as ← @getAppArgs RState T.I coreWalkFuel x.e
      pure (as.length, h)) fuelTop

end Callees

section Part114

variable [XHost] (T : TierI)

/-- **`ib_nest_occ(rdi names, rsi n, rdx lo, rcx hi, r8 e)`**: M4b's `nestOcc names lo hi e` at
`T.I`, `eax` 0/1; the names list owned and handed back unchanged. -/
def nestOccRK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.NestOccRArgs) :=
  rmC T.V { regs := ConLecheX86.Prove.F11.NestOccRArgs.regs, res := resB, xcells := ConLecheX86.Prove.F11.NestOccRArgs.cells,
            xacc := ConLecheX86.Prove.F11.NestOccRArgs.acc, need := nd }
    (fun x _ _ => @nestOcc RState T.I (IbList.hs x.vs) x.lo x.hi x.e) fuelTop

def nestOccROK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.NestOccRArgs) :=
  rmC T.V { regs := ConLecheX86.Prove.F11.NestOccRArgs.regs, res := resB, xcells := fun x => HsRO x.nA (IbList.hs x.vs),
            xacc := ConLecheX86.Prove.F11.NestOccRArgs.acc, need := nd }
    (fun x _ _ => @nestOcc RState T.I (IbList.hs x.vs) x.lo x.hi x.e) fuelTop

def replaceEraseK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.RfeArgs) :=
  rmC T.V { regs := ConLecheX86.Prove.F11.RfeArgs.regs, res := resH, xcells := ConLecheX86.Prove.F11.RfeArgs.cells, xacc := ConLecheX86.Prove.F11.RfeArgs.acc, need := nd }
    (fun x _ _ => @eraseFVarTysF2 RState T.I x.e) fuelTop

/-- **`st_mk_const(rdi n, rsi us)`**: M4b's `internConstE n us` at `T.I`. -/
def mkConstK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.NuArgs) :=
  rmC T.V { regs := ConLecheX86.Prove.F11.NuArgs.regs, res := resH, need := nd } (fun x _ _ => @internConstEF2 RState T.I x.n x.us) fuelTop

/-- **`lvl_equiv(rdi u, rsi v)`**: M4b's `lvlEq? u v` at `T.I` (`IndCtx.isEquivL`), coded `0 / 1 / 2`
in `eax`. -/
def lvlEquivK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.LuArgs) :=
  rmC T.V { regs := ConLecheX86.Prove.F11.LuArgs.regs, res := ConLecheX86.Prove.F11.resOB3K, need := nd } (fun x _ _ => @lvlEq? RState T.I x.u x.v) fuelTop

/-- **`has_loose_bvar_in(rdi d, rsi w, rdx e)`**: M3b's
`hasLooseBVarInH d w e`, `eax` 0/1. -/
def hasLooseBVarInK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.HlbArgs) :=
  rmC T.V { regs := ConLecheX86.Prove.F11.HlbArgs.regs, res := resB, need := nd } (fun x _ _ => hasLooseBVarInH x.d x.w x.e) fuelTop

end Part114

section CalleesMatch

variable [XHost] (T : TierI)

def lvlEqListK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.LLArgs) :=
  rmC T.V { regs := ConLecheX86.Prove.F11.LLArgs.regs, res := ConLecheX86.Prove.F11.resOB3, need := nd } (fun x _ _ => @lvlsEq? RState T.I x.us x.vs) fuelTop

def hlbInK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.HlbArgs) :=
  rmC T.V { regs := ConLecheX86.Prove.F11.HlbArgs.regs, res := resB, need := nd } (fun x _ _ => hasLooseBVarInH x.d x.w x.e) fuelTop

def fvarRangeK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.E1) :=
  rmC T.V { regs := ConLecheX86.Prove.F11.E1.regs, res := ConLecheX86.Prove.F11.resL, need := nd } (fun x _ _ => @fvarB RState T.I coreWalkFuel x.e) fuelTop

def replaceCanonK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.RfcArgs) :=
  rmC T.V { regs := ConLecheX86.Prove.F11.RfcArgs.regs, res := resH, xcells := ConLecheX86.Prove.F11.RfcArgs.cells, xacc := ConLecheX86.Prove.F11.RfcArgs.acc, need := nd }
    (fun x _ _ => @targetCanonParamsF2 RState T.I (x.pfvs.map BitVec.toNat) x.e) fuelTop

end CalleesMatch

section PinsMakers

variable [XHost] (T : TierI)

def internStrK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.StrA) :=
  rmC T.V { regs := ConLecheX86.Prove.F11.StrA.regs, res := ConLecheX86.Prove.F11.resStr, xcells := fun a => a.p ↦ₛ ConLecheX86.Prove.F11.strBytes a.x,
            xacc := fun a => RdOK a.p (ConLecheX86.Prove.F11.strBytes a.x).length, need := nd }
    (fun a _ _ => Red.runW (·.internSC2 a.x)) fuelTop

def mkNStrK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.NS) :=
  rmC T.V { regs := ConLecheX86.Prove.F11.NS.regs, res := ConLecheX86.Prove.F11.resName, need := nd } (fun a _ _ => Red.runW (·.mkNStr2 a.p a.s)) fuelTop

def mkNAnonK (nd : Nat) : Contract (KArgs T.V Unit) :=
  rmC T.V { regs := fun _ _ _ => True, res := ConLecheX86.Prove.F11.resName, need := nd } (fun _ _ _ => Red.runW (·.mkNAnon2)) fuelTop

end PinsMakers

end ConLecheX86.F2.Prove.F11
