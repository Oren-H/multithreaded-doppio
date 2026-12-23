import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.Prove.F11.RfvC
import ConLecheX86.Prove.F11.RappC
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.ReplaceK

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.F7

namespace ConLecheX86.F2.Prove.F11.ReplaceK
open_if_ns ConLecheX86.Prove.F11.ReplaceK
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

open_if_ns ConLecheX86.Prove.F11.Replace
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace

variable (T : TierI) [XHost]

/-! ## `ib_replace_fvars` -/

def replaceFVarsK (nd : Nat) : Contract (ConLecheX86.F2.Prove.F7.KArgs T.V ConLecheX86.Prove.F11.ReplaceK.RFA) :=
  ConLecheX86.F2.Prove.F7.rmC T.V { regs := ConLecheX86.Prove.F11.ReplaceK.RFA.regs, res := resH, xcells := fun x => Rfv.FvOwn x.p x.F, need := nd }
    (fun x _ _ => @replaceFVarsF2 RState T.I x.F x.e) fuelTop

/-! ## `ib_replace_apps` -/

/-- **`ib_replace_apps(rdi p, rsi k, rdx us, rcx n, r8 e)` in the knot form**: M4b's `replaceApps names us 0 n e`
at `T.I` (both callers pass `b = 0`), `rax` the handle; the names lent read-only and handed back. -/
def replaceAppsK (nd : Nat) : Contract (ConLecheX86.F2.Prove.F7.KArgs T.V ConLecheX86.Prove.F11.ReplaceK.RAA) :=
  ConLecheX86.F2.Prove.F7.rmC T.V { regs := ConLecheX86.Prove.F11.ReplaceK.RAA.regs, res := resH, xcells := fun x => HsRO x.p x.names, need := nd }
    (fun x _ _ => @replaceAppsF2 RState T.I x.names x.us 0 x.n x.e) fuelTop

/-! ## The models at `T.I` are the memo-free walks -/

/-- `replaceFVars` at `T.I` on a well-formed store is the memo-free walk (RfvPolicy's link at `T.I`). -/
theorem replaceFVars_T {F : FvMap} {e : Handle} {σ : RState} {r : Handle} {st' : Store} (hwf : σ.store.WF2)
    (hok : FvMapOK σ.store F) (hrun : ConLecheX86.F2.Prove.F11.Replace.rfv F e σ.store = some (r, st')) :
    @replaceFVarsF2 RState T.I F e σ = .ok (r, { σ with store := st' }) :=
  replaceFVars_run T.I T.store_eq T.setStore_eq hwf hok hrun

end ConLecheX86.F2.Prove.F11.ReplaceK
