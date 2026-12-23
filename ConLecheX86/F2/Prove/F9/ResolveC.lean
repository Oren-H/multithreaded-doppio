import ConLecheX86.Prove.F9.ResolveC
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86Text.F2
import ConLecheX86.M4b.Shim
import ConLecheX86.M4a.Names
import ConLecheX86.M4a.Walks
import ConLecheX86.Prove.F9.SorryLive
import ConLecheX86.F2.Prove.F9.UcCrForm
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.CrCode
import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F9.Resolve
open ConLecheX86.Prove.F9.Resolve (LpsArg EArg stopLabel unresClass)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Resolve

variable [XHost] (T : ConLecheX86.F2.Prove.F11.TierI)

/-- **`all_lparams_defined(rdi L, rsi e)`**: M4b's `allLevelParamsDefined lps e`, the list read-only at `L`. Every
entry of `lps` is a name (`decNs`): the model reads the names back first (`lps.mapM readNameM`, which fails on a
handle that is not a name), the text compares handles and never fails there. -/
def allLPDN (nd : Nat) : Contract (KArgs T.V LpsArg) :=
  rmC T.V { regs := fun σ x t => t.regs.rdi.toBitVec = x.L ∧ t.regs.rsi.toBitVec.toNat = x.e ∧ LiveE σ.store x.e ∧
              (σ.store.decNs x.lps).isSome,
            res := resB, xcells := fun x => LpsRO x.L x.lps, need := nd }
    (fun x _ _ => @ConLecheX86.Model.Ind.allLevelParamsDefined RState T.I x.lps x.e) fuelTop

/-- **`consts_resolve(rdi e)`**: M4b's `constsResolveFFast fe e`. -/
def constsResolveDC (nd : Nat) : Contract (KArgs T.V EArg) :=
  rmC T.V { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.e ∧ LiveE σ.store x.e, res := resB, need := nd }
    (fun x fe _ => @ConLecheX86.Model.Ind.constsResolveFFastF2 RState T.I fe x.e) fuelTop

/-- **`unres_class(rdi e)`**: NEVER RETURNS (the model throws the class, so the post is never met); it leaves at
the exit of `unresClass`, or at `cl_exhausted` (uc_go's stack guard: the model's walks have no depth bound). -/
def unresBase (nd : Nat) : Contract (KArgs T.V EArg) :=
  rmC T.V { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.e ∧ LiveE σ.store x.e,
            res := fun (_ : Unit) _ _ => False, need := nd }
    (fun x fe _ => fun σ => .error (unresClass σ.store fe x.e)) fuelTop

/-- `unres_class` with the entry fact that the written code needs beside the model function: `sorryAx`'s name is
interned (`SorryLive`). The one written walk serves both of the model's walks with the mode in `r13`, and mode 0 is
the other walk's. The names in the H area are in `UcLink.hnames`. -/
def unresDC (nd : Nat) : Contract (KArgs T.V EArg) :=
  { unresBase T nd with
    args := fun a t => (unresBase T nd).args a t ∧ ConLecheX86.Prove.F9.Uc.SorryLive a.σ.store a.fe.wk
    ends := fun a t l s => ConLecheX86.Prove.Exit.GiveUpAt t l s ∧
      (l = stopLabel (unresClass a.σ.store a.fe a.a.e) ∨ l = Kraken.Labels.label! "cl_exhausted") }