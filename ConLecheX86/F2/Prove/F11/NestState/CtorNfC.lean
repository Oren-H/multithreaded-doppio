import ConLecheX86.Prove.F11.NestState
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.NestState.CtorNfC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.F7

namespace ConLecheX86.F2.Prove.F11.NestSt.CtorNf
open_if_ns ConLecheX86.Prove.F11.NestSt.CtorNf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.NestSt ConLecheX86.Prove.F11.NestSt.CtorNf

open_if_ns ConLecheX86.Prove.F11.Replace
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace
open ConLecheX86.Prove.F11.Nest (NctxFix ProgRO FrameCells NFrame NsCells NsAcc nsOut)

variable (T : TierI) [XHost]

noncomputable def rfvK (nd : Nat) : Contract (ConLecheX86.F2.Prove.F7.KArgs T.V ConLecheX86.Prove.F11.NestSt.CtorNf.RFA) :=
  ConLecheX86.F2.Prove.F7.rmC T.V { regs := ConLecheX86.Prove.F11.NestSt.CtorNf.RFA.regs, res := resH, xcells := fun x => Rfv.FvOwn x.p x.F, need := nd }
    (fun x _ _ => @replaceFVarsF2 RState T.I x.F x.e) fuelTop

/-! ## `ib_nest_ctor_nf(rdi FRAME, rsi name, edx closed)` -/

/-- The model: M4b's `nestCtorNf ctx prog us ds cv closed`, then the caller's push. -/
noncomputable def model (x : ConLecheX86.Prove.F11.NestSt.CtorNf.NfA) : RM NestState := do
  let nf ← @nestCtorNfF2 RState T.I x.ctx x.prog x.fr.us x.fr.ds x.cv x.closed
  pure { x.ns with ctorNfs := x.ns.ctorNfs.push nf }

/-- The ghost's facts beside the registers (`ibWC`'s `wargs`), the nest contracts' `nestW`: the W_IB
room's base is not address 0, so the new NFS cell (at the room's top) is not the chain's end mark `0`
(`NfsChain`'s `h ≠ 0`); and `NsRoomOK` of the entry's top (it bounds `NC_NNFS`). -/
abbrev nfWargs : IArgs T ConLecheX86.Prove.F11.NestSt.CtorNf.NfA → Prop := F2.Prove.F11.Nest.nestW T (·.ns)

/-- **`ib_nest_ctor_nf`**: M4b's `nestCtorNf ctx prog fr.us fr.ds cv closed` pushed onto `ns.ctorNfs`; the state's
keys and active keys unchanged. -/
noncomputable def ctorNfC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.NestSt.CtorNf.NfA) :=
  ibWC T (ConLecheX86.Prove.F11.NestSt.CtorNf.nfSig nd) (fun x => NsCells x.C x.ns) (fun x _ => model T x) (nfWargs T)

end ConLecheX86.F2.Prove.F11.NestSt.CtorNf
