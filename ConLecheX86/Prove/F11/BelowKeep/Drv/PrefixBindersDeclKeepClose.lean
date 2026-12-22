import ConLecheX86.Prove.F11.Drv.PrefixBindersDeclKeep
import ConLecheX86.Prove.F11.Blk.ReadBlockDecl
import ConLecheX86.Prove.F11.Iota.BlockReadsDecl113
import ConLecheX86.Prove.F11.Drv.OpenPisDeclKeep
import ConLecheX86.Prove.F11.Drv.BlockDeclKeepShared
import ConLecheX86.Prove.F11.BelowKeep.Arms
import ConLecheX86.Prove.F11.BelowKeep.ArmsAxioms
import ConLecheX86.Prove.F11.BelowKeep.Base
import ConLecheX86.Prove.F11.BelowKeep.Bodies
import ConLecheX86.Prove.F11.BelowKeep.ClassLiveRun
import ConLecheX86.Prove.F11.BelowKeep.ClassWalk
import ConLecheX86.Prove.F11.BelowKeep.DK
import ConLecheX86.Prove.F11.BelowKeep.Defeq
import ConLecheX86.Prove.F11.BelowKeep.EnvDecOK
import ConLecheX86.Prove.F11.BelowKeep.IndRoute
import ConLecheX86.Prove.F11.BelowKeep.Infer
import ConLecheX86.Prove.F11.BelowKeep.Iota
import ConLecheX86.Prove.F11.BelowKeep.IotaRead
import ConLecheX86.Prove.F11.BelowKeep.Levels
import ConLecheX86.Prove.F11.BelowKeep.M3a
import ConLecheX86.Prove.F11.BelowKeep.M3aShared
import ConLecheX86.Prove.F11.BelowKeep.M3c
import ConLecheX86.Prove.F11.BelowKeep.NatPins.Tier
import ConLecheX86.Prove.F11.BelowKeep.NatPins.Walk
import ConLecheX86.Prove.F11.BelowKeep.NestAnch
import ConLecheX86.Prove.F11.BelowKeep.NestAnchRead
import ConLecheX86.Prove.F11.BelowKeep.NestLiveC
import ConLecheX86.Prove.F11.BelowKeep.NestLiveClosed
import ConLecheX86.Prove.F11.BelowKeep.NestLivePos
import ConLecheX86.Prove.F11.BelowKeep.NestWalk
import ConLecheX86.Prove.F11.BelowKeep.PosWalk
import ConLecheX86.Prove.F11.BelowKeep.PropPW
import ConLecheX86.Prove.F11.BelowKeep.QuotAt
import ConLecheX86.Prove.F11.BelowKeep.QuotAtJoin
import ConLecheX86.Prove.F11.BelowKeep.QuotAtWalk
import ConLecheX86.Prove.F11.BelowKeep.Replace
import ConLecheX86.Prove.F11.BelowKeep.Shared
import ConLecheX86.Prove.F11.BelowKeep.Tier
import ConLecheX86.Prove.F11.BelowKeep.WhnfCore
import ConLecheX86.Prove.F11.BelowKeep.Drv.PrefixBindersDeclKeep

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.BelowKeep.Drv.DeclKeepPBClose
open ConLecheX86.Prove.F11.BelowKeep.ArmsKeep
open ConLecheX86.Prove.F11.BelowKeep
open ConLecheX86.Prove.F11.BelowKeep.Bodies
open ConLecheX86.Prove.F11.BelowKeep.ClassLiveRun
open ConLecheX86.Prove.F11.BelowKeep.ClassWalk
open ConLecheX86.Prove.F11.BelowKeep.DKA
open ConLecheX86.Prove.F11.BelowKeep.Defeq
open ConLecheX86.Prove.F11.BelowKeep.TierLaw
open ConLecheX86.Prove.F11.BelowKeep.IndRoute
open ConLecheX86.Prove.F11.BelowKeep.Infer
open ConLecheX86.Prove.F11.BelowKeep.Iota
open ConLecheX86.Prove.F11.BelowKeep.IotaRead
open ConLecheX86.Prove.F11.BelowKeep.Levels
open ConLecheX86.Prove.F11.BelowKeep.M3a
open ConLecheX86.Prove.F11.BelowKeep.M3aShared
open ConLecheX86.Prove.F11.BelowKeep.M3c
open ConLecheX86.Prove.F11.BelowKeep.NatPinsX
open ConLecheX86.Prove.F11.BelowKeep.NestAnch
open ConLecheX86.Prove.F11.BelowKeep.NestAnchRead
open ConLecheX86.Prove.F11.BelowKeep.NestLiveC
open ConLecheX86.Prove.F11.BelowKeep.NestWalk
open ConLecheX86.Prove.F11.BelowKeep.PosWalk
open ConLecheX86.Prove.F11.BelowKeep.PropPW
open ConLecheX86.Prove.F11.BelowKeep.QuotAtX
open ConLecheX86.Prove.F11.BelowKeep.PinnedX
open ConLecheX86.Prove.F11.BelowKeep.Replace
open ConLecheX86.Prove.F11.BelowKeep.Shared
open ConLecheX86.Prove.F11.BelowKeep.WhnfCore

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.BelowKeep.DKA
open ConLecheX86.Prove.F11.BelowKeep.Drv.DeclKeepPB

variable (T : TierI)

theorem dkA_openPis (n : Nat) (e : Handle) (i : Nat) :
    DKX (@openPisAtFvarsF RState T.I n e i) :=
  ConLecheX86.Prove.F11.BelowKeep.Shared.dkx_openPisAtFvarsF T n e i

theorem dkA_getAppArgs (fuel : Nat) (h : Handle) : DKX (@getAppArgs RState T.I fuel h) :=
  ConLecheX86.Prove.F11.BelowKeep.IotaRead.dkr_getAppArgs T fuel h

theorem dkx_prefixBinders_ipw
    (h_ipw : ∀ (ds : List Handle) (ty : Handle), DKX (@instPisWith RState T.I ds ty))
    (g : ClassGen) : DKX (@ClassGen.prefixBinders RState T.I g) :=
  dkx_prefixBinders T h_ipw (dkA_openPis T) (dkA_getAppArgs T) g

/-- The same in the `ExtTop` form a caller reads. -/
theorem prefix_binders_decl_ipw
    (h_ipw : ∀ (ds : List Handle) (ty : Handle), DKX (@instPisWith RState T.I ds ty))
    {g : ClassGen} {σ σ' : RState} {v : Option (List Handle)}
    (h : @ClassGen.prefixBinders RState T.I g σ = .ok (v, σ')) : ExtTop σ.store σ'.store :=
  dkx_prefixBinders_ipw T h_ipw g σ v σ' h

/-- **`minorTy` with one premise**, the piece other rows reach on their own. -/
theorem dkx_minorTy_ipw
    (h_ipw : ∀ (ds : List Handle) (ty : Handle), DKX (@instPisWith RState T.I ds ty))
    (g : ClassGen) (c : Nat) (x : ClassCtor) (d : Nat) :
    DKX (@ClassGen.minorTy RState T.I g c x d) :=
  dkx_minorTy T h_ipw (dkA_openPis T) (dkA_getAppArgs T) g c x d

/-- **`major` and `motiveTy` with one premise.** -/
theorem dkx_major_ipw
    (h_ipw : ∀ (ds : List Handle) (ty : Handle), DKX (@instPisWith RState T.I ds ty))
    (g : ClassGen) (c d : Nat) : DKX (@ClassGen.major RState T.I g c d) :=
  dkx_major T h_ipw (dkA_openPis T) g c d

theorem dkx_motiveTy_ipw
    (h_ipw : ∀ (ds : List Handle) (ty : Handle), DKX (@instPisWith RState T.I ds ty))
    (g : ClassGen) (c d : Nat) : DKX (@ClassGen.motiveTy RState T.I g c d) :=
  dkx_motiveTy T h_ipw (dkA_openPis T) g c d

/-- **`ihParts` needs no premise at all** once both walks come from the head. -/
theorem dkx_ihParts' (g : ClassGen) (t tele : Nat) (w : Handle) (d : Nat) :
    DKX (@ClassGen.ihParts RState T.I g t tele w d) :=
  dkx_ihParts T (dkA_openPis T) (dkA_getAppArgs T) g t tele w d
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_ihParts')

theorem dkA_instPisWith (args : List Handle) (e : Handle) : DKX (@instPisWith RState T.I args e) :=
  ConLecheX86.Prove.F11.BelowKeep.Shared.dkx_instPisWith T args e

/-- **`prefixBinders` keeps the three declaration numbers, with no premise at all.** The row
`post:declkeep:genRecCheck>prefixBinders`, closed: no tier law, no callee hypothesis, nothing for a caller to
discharge. -/
theorem dkx_prefixBinders_closed (g : ClassGen) : DKX (@ClassGen.prefixBinders RState T.I g) :=
  dkx_prefixBinders_ipw T (dkA_instPisWith T) g

/-- The same in the `ExtTop` form a caller reads. -/
theorem prefix_binders_decl_closed {g : ClassGen} {σ σ' : RState} {v : Option (List Handle)}
    (h : @ClassGen.prefixBinders RState T.I g σ = .ok (v, σ')) : ExtTop σ.store σ'.store :=
  dkx_prefixBinders_closed T g σ v σ' h

/-- `minorTy`, `major` and `motiveTy` premise-free too, for the rows that reach them on their own. -/
theorem dkx_minorTy_closed (g : ClassGen) (c : Nat) (x : ClassCtor) (d : Nat) :
    DKX (@ClassGen.minorTy RState T.I g c x d) :=
  dkx_minorTy_ipw T (dkA_instPisWith T) g c x d

theorem dkx_major_closed (g : ClassGen) (c d : Nat) : DKX (@ClassGen.major RState T.I g c d) :=
  dkx_major_ipw T (dkA_instPisWith T) g c d

theorem dkx_motiveTy_closed (g : ClassGen) (c d : Nat) : DKX (@ClassGen.motiveTy RState T.I g c d) :=
  dkx_motiveTy_ipw T (dkA_instPisWith T) g c d

scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_prefixBinders_closed)
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_minorTy_closed)
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_major_closed)
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_motiveTy_closed)

end ConLecheX86.Prove.F11.BelowKeep.Drv.DeclKeepPBClose
