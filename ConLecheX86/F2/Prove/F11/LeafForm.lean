import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.M4b.StructParts
import ConLecheX86.M4b.StructInstall
import ConLecheX86.M4b.BlockInstall
import ConLecheX86.M4b.Positivity
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.LeafForm

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Leaf
open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Leaf

/-! ## Handles of the other kinds -/

/-! ## Answers -/

/-! ## Arguments of the callees -/

section Callees

variable [XHost] (T : TierI)

/-- **`st_mk_lzero()`**: M4b's `zeroLevel` (`internLNode .zero`). -/
def mkLZeroK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.Leaf.U0) :=
  rmC T.V { regs := fun _ _ _ => True, res := ConLecheX86.Prove.F11.Leaf.resLv, need := nd }
    (fun _ _ _ => @zeroLevelF2 RState T.I) fuelTop

/-- **`st_mk_lparam(rdi n)`**: M4b's `internLNode (.param n)`, `n` a name handle. -/
def mkLParamK (nd : Nat) : Contract (KArgs T.V N1) :=
  rmC T.V { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.v ∧ ConLecheX86.Prove.F11.Leaf.LiveNm σ.store x.v, res := ConLecheX86.Prove.F11.Leaf.resLv, need := nd }
    (fun x _ _ => @internLNodeF2 RState T.I (.param x.v)) fuelTop

/-- **`st_mk_llist(rdi p, rsi k)`**: M4b's `internLsNode hs`, the `k` level handles read (not changed) at `p`. -/
def mkLListK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.Leaf.PL) :=
  rmC T.V { regs := fun σ x t => t.regs.rdi.toBitVec = x.p ∧ t.regs.rsi.toBitVec.toNat = x.hs.length ∧
              (∀ h ∈ x.hs, ConLecheX86.Prove.F11.Leaf.LiveL σ.store h),
            res := ConLecheX86.Prove.F11.Leaf.resLs, xcells := fun x => IbList x.p (ConLecheX86.Prove.F11.Leaf.u32s x.hs), xacc := fun x => RdOK x.p (4 * x.hs.length),
            need := nd }
    (fun x _ _ => @internLsNodeMkF2 RState T.I x.hs) fuelTop

/-- **`st_mk_pi(rdi t, rsi b)`**: M4b's `internForallEE t b`. -/
def mkPiK (nd : Nat) : Contract (KArgs T.V HH) :=
  rmC T.V { regs := HH.regs, res := resH, need := nd }
    (fun x _ _ => @internForallEEF2 RState T.I x.a x.b) fuelTop

/-- **`st_mk_fvar(rdi idx, rsi ty)`**: M4b's `internFVarE idx ty`. -/
def mkFVarIK (nd : Nat) : Contract (KArgs T.V NH) :=
  rmC T.V { regs := ConLecheX86.Prove.F11.Leaf.NHf.regs, res := resH, need := nd }
    (fun x _ _ => @internFVarEF2 RState T.I x.i x.h) fuelTop

/-- **`inst1(rdi e, rsi v, rdx d)`**: M4b's `instantiate1Fast coreWalkFuel e v d`. -/
def inst1IK (nd : Nat) : Contract (KArgs T.V HHN) :=
  rmC T.V { regs := HHN.regs, res := resH, need := nd }
    (fun x _ _ => @instantiate1FastF2 RState T.I coreWalkFuel x.e x.v x.d) fuelTop

/-- **`abs1(rdi e, rsi d, rdx 0)`**: M4b's `abstract1Fast coreWalkFuel e d 0`. It is a different definition from `Infer.abs1I`'s model (M3a's `abstract1H`), but not
a different function at a tier's context: there `runStoreW` is `Red.runW` (`InstPis.tier_runStoreW`), and the
walk `abs1W` gives the same result under any memo policy (`Walk.abs1W_policy_indep`), so a contract of
`Infer.abs1I` transfers to this one. `absRangeK` below is
a different function (four arguments, `absRangeW`). -/
def abs1IK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F7.HD) :=
  rmC T.V { regs := ConLecheX86.Prove.F7.HD.regs0, res := ConLecheX86.Prove.F7.resH, need := nd }
    (fun x _ _ => @abstract1FastF2 RState T.I coreWalkFuel x.i x.d 0) fuelTop

/-- **`abs_range(rdi e, rsi d, rdx k, rcx c)`**: M4b's `abstractRangeFast coreWalkFuel e d k c`. -/
def absRangeK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.Leaf.HNNN) :=
  rmC T.V { regs := ConLecheX86.Prove.F11.Leaf.HNNN.regs, res := resH, need := nd }
    (fun x _ _ => @abstractRangeFastF2 RState T.I coreWalkFuel x.e x.d x.k x.c) fuelTop

/-- **`lvl_leq(rdi u, rsi v)`**: M4b's `lvlLeq? u v` (the context's `leqL`), coded `0 / 1 / 2` in `eax`. -/
def lvlLeqK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.LuArgs) :=
  rmC T.V { regs := ConLecheX86.Prove.F11.LuArgs.regs, res := ConLecheX86.Prove.F11.resOB3K, need := nd } (fun x _ _ => @lvlLeq? RState T.I x.u x.v) fuelTop

/-- **`lps_has(rdi X, rsi n, edx h)`**: `xs.contains h` (a pure read; the state unchanged). -/
def lpsHasK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.Leaf.XH) :=
  rmC T.V { regs := ConLecheX86.Prove.F11.Leaf.XH.regs, res := resB, xcells := fun x => IbList x.X (ConLecheX86.Prove.F11.Leaf.u32s x.xs),
            xacc := fun x => RdOK x.X (4 * x.xs.length), need := nd }
    (fun x _ _ => pure (x.xs.contains x.h)) fuelTop

end Callees

/-! ## One added entry condition -/

/-! ## The contracts of the six -/

section Own

variable [XHost] (T : TierI)

/-- **`ib_param_levels(rdi L) → rax`**: M4b's `paramLevels lps`, a level list. The text's frame: three
pushes; its buffer of `k` u32 below them is tested against the limit word. -/
def paramLevelsG (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.Leaf.PLvA) :=
  rmC T.V { regs := ConLecheX86.Prove.F11.Leaf.PLvA.regs, res := ConLecheX86.Prove.F11.Leaf.resLs, xcells := fun x => ConLecheX86.Prove.F11.ROCells x.R, xacc := fun x => ConLecheX86.Prove.F11.ROAcc x.R,
            need := nd }
    (fun x _ _ => @paramLevelsMkF2 RState T.I x.lps) fuelTop

/-- **`ib_struct_ctor_resid(...) → eax`**: M4b's `structCtorResidOk T lps nP o nIdx cbody`. -/
def ctorResidG (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.Leaf.ResA) :=
  rmC T.V { regs := ConLecheX86.Prove.F11.Leaf.ResA.regs, res := resB, xcells := fun x => ConLecheX86.Prove.F11.ROCells x.R, xacc := fun x => ConLecheX86.Prove.F11.ROAcc x.R,
            need := nd }
    (fun x _ _ => @structCtorResidOkMkF2 RState T.I x.T x.lps x.nP x.o x.nIdx x.cbody) fuelTop

/-- **`ib_check_struct_doms(...) → eax`**: `structDomsM mode fe off fvs gs n`. -/
def structDomsG (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.Leaf.DomsA) :=
  ConLecheX86.Prove.F11.Leaf.xa (rmC T.V {
                regs := ConLecheX86.Prove.F11.Leaf.DomsA.regs, res := resB,
                xcells := fun x => IbList x.F (ConLecheX86.Prove.F11.Leaf.u32s x.fvs) ∗ IbList x.G (ConLecheX86.Prove.F11.Leaf.u32s x.gs),
                xacc := fun x => RdOK x.F (4 * x.fvs.length) ∧ RdOK x.G (4 * x.gs.length), need := nd }
    (fun x fe _ => @ConLecheX86.Prove.F11.Leaf.structDomsM RState T.I x.mode fe x.off x.fvs x.gs x.n) fuelTop) (fun a _ => a.e = false)

/-- **`ib_field_sorts(...)`**: M4b's `checkStructFieldSortsI mode fe isProp large s nP fvs idx nF`. -/
def fieldSortsG (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.Leaf.FieldA) :=
  ConLecheX86.Prove.F11.Leaf.xa (rmC T.V {
                regs := ConLecheX86.Prove.F11.Leaf.FieldA.regs, res := ConLecheX86.Prove.F11.resU,
                xcells := fun x => IbList x.F (ConLecheX86.Prove.F11.Leaf.u32s x.fvs) ∗ IbList x.X (ConLecheX86.Prove.F11.Leaf.u32s x.idx),
                xacc := fun x => RdOK x.F (4 * x.fvs.length) ∧ RdOK x.X (4 * x.idx.length), need := nd }
    (fun x fe _ => @checkStructFieldSortsIF2 RState T.I x.mode fe x.isProp x.large x.s x.nP x.fvs x.idx x.nF)
    fuelTop) (fun a _ => a.e = false)

/-- **`ib_close_tele(...) → rax`**: M4b's `closeTelescope ds i body`. The text's frame: 40 bytes; its
buffer of `n + 1` u32 below them is tested against the limit word. -/
def closeTeleG (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.Leaf.ClA) :=
  rmC T.V { regs := ConLecheX86.Prove.F11.Leaf.ClA.regs, res := resH, xcells := fun x => IbList x.L (ConLecheX86.Prove.F11.Leaf.u32s x.ds),
            xacc := fun x => RdOK x.L (4 * x.ds.length), need := nd }
    (fun x _ _ => @closeTelescopeF2 RState T.I x.ds x.i x.body) fuelTop

/-- **`ib_whnf_tele(edi e, rsi n, rdx i) → rax s, rdx L`**, in the knot form that takes from the room: M4b's `whnfTelescope mode fe i n e []`. -/
def whnfTeleK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.Leaf.WtA) :=
  ConLecheX86.Prove.F11.Leaf.xa (rmCO T.V (ConLecheX86.Prove.F11.Leaf.whnfTeleSig nd) (fun x fe _ => @whnfTelescopeF2 RState T.I x.mode fe x.i x.n x.e []) fuelTop)
    (fun a _ => a.e = false)

end Own

end ConLecheX86.F2.Prove.F11.Leaf
