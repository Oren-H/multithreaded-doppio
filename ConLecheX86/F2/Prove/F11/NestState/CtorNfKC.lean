import ConLecheX86.F2.Prove.F11.NestState.CtorNfC
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.Prove.F11.NestState.CtorNfC
import ConLecheX86.Prove.F11.TierKeepW
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F11.NestSt.CtorNf

open ConLecheX86.Prove.F11.Nest (NsCells)

variable (T : ConLecheX86.F2.Prove.F11.TierI) [XHost]

/-- **`ib_nest_ctor_nf`, keeping the environment's image**: `ctorNfC` whose post also says `x'.env = a.x.env`. -/
noncomputable def ctorNfKC (nd : Nat) : Contract (ConLecheX86.F2.Prove.F11.IArgs T ConLecheX86.Prove.F11.NestSt.CtorNf.NfA) :=
  ConLecheX86.F2.Prove.F11.ibKWC T (ConLecheX86.Prove.F11.NestSt.CtorNf.nfSig nd) (fun x => NsCells x.C x.ns)
    (fun x _ => model T x) (nfWargs T)

/-- The outcomes of `ctorNfKC` are `ibKWC`'s (unfolded). -/
theorem out_eqK (nd : Nat) (x : ConLecheX86.F2.Prove.F11.IArgs T ConLecheX86.Prove.F11.NestSt.CtorNf.NfA) (R : SepProp)
    (ra : Int64) (t : MachineData) (st : MachineState) :
    (ctorNfKC T nd).Outcome 0 x R ra t st =
      (ConLecheX86.F2.Prove.F11.ibKWC T (ConLecheX86.Prove.F11.NestSt.CtorNf.nfSig nd) (fun x => NsCells x.C x.ns)
        (fun x _ => model T x) (nfWargs T)).Outcome 0 x R ra t st :=
  rfl

end ConLecheX86.F2.Prove.F11.NestSt.CtorNf
