import ConLecheX86.F2.Prove.F9.ResolveC
import ConLecheX86.M4a.ResWalk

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

/-- **`cv_resolve`'s model in the marking form**: at a boundary view (`S_OVL_N = 0`) M4a's marking walk
`resMarkH` with its store written back; under an overlay `constsResolveFFastF2`. On `false`, unres_class's class
on the store after the walk. -/
noncomputable def cvResolveKR (fe : EnvV) (e : Handle) : ConLecheX86.Model.Ind.AM RState Unit :=
  if fe.ovl.isEmpty then fun σ =>
    match resMarkH σ.store fe (natLitH σ.store fe fe.wk) (litFlagsH σ.store fe fe.wk) e with
    | some (true, st') => .ok ((), { σ with store := st' })
    | some (false, st') => .error (unresClass st' fe e)
    | none => .error .exhausted
  else do
    if (← @ConLecheX86.Model.Ind.constsResolveFFastF2 RState T.I fe e) then pure ()
    else fun σ => .error (unresClass σ.store fe e)

/-- **`cv_resolve(rdi e)`, marking form**: `cvResolveKR`. Its give-ups are any exit (`rmC`'s `GiveUpAt`). -/
noncomputable def cvResolveBaseR (nd : Nat) : Contract (KArgs T.V EArg) :=
  rmC T.V { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.e ∧ LiveE σ.store x.e,
            res := fun (_ : Unit) _ _ => True, need := nd }
    (fun x fe _ => cvResolveKR T fe x.e) fuelTop

/-- The same added entry fact as `unresDC` (`cv_resolve` calls `unres_class`). -/
noncomputable def cvResolveDCR (nd : Nat) : Contract (KArgs T.V EArg) :=
  { cvResolveBaseR T nd with
    args := fun a t => (cvResolveBaseR T nd).args a t ∧
      ConLecheX86.Prove.F9.Uc.SorryLive a.σ.store a.fe.wk }

end ConLecheX86.F2.Prove.F9.Resolve
