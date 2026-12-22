import ConLecheX86.Prove.F11.Drv.PrefixBindersDeclKeep
import ConLecheX86.Prove.F11.Blk.ReadBlockDecl
import ConLecheX86.Prove.F11.Iota.BlockReadsDecl113
import ConLecheX86.Prove.F11.Drv.OpenPisDeclKeep
import ConLecheX86.Prove.F11.Drv.BlockDeclKeepShared

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.Drv.DeclKeepPBClose

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.DeclKeepA
open ConLecheX86.Prove.F11.Drv.DeclKeepPB

variable (T : TierI)

theorem dkA_openPis (n : Nat) (e : Handle) (i : Nat) :
    DK (@openPisAtFvarsF RState T.I n e i) :=
  ConLecheX86.Prove.F11.Drv.OpenPisDeclKeep.dk_openPisAtFvarsF T n e i

theorem dkA_getAppArgs (fuel : Nat) (h : Handle) : DK (@getAppArgs RState T.I fuel h) :=
  ConLecheX86.Prove.F11.BlockReadsDecl.dk_getAppArgs T fuel h

theorem dk_prefixBinders_ipw
    (h_ipw : ∀ (ds : List Handle) (ty : Handle), DK (@instPisWith RState T.I ds ty))
    (g : ClassGen) : DK (@ClassGen.prefixBinders RState T.I g) :=
  dk_prefixBinders T h_ipw (dkA_openPis T) (dkA_getAppArgs T) g

/-- The same in the `DeclFlags` form a caller reads. -/
theorem prefix_binders_decl_ipw
    (h_ipw : ∀ (ds : List Handle) (ty : Handle), DK (@instPisWith RState T.I ds ty))
    {g : ClassGen} {σ σ' : RState} {v : Option (List Handle)}
    (h : @ClassGen.prefixBinders RState T.I g σ = .ok (v, σ')) : DeclFlags σ.store σ'.store :=
  dk_prefixBinders_ipw T h_ipw g σ v σ' h

/-- **`minorTy` with one premise**, the piece other rows reach on their own. -/
theorem dk_minorTy_ipw
    (h_ipw : ∀ (ds : List Handle) (ty : Handle), DK (@instPisWith RState T.I ds ty))
    (g : ClassGen) (c : Nat) (x : ClassCtor) (d : Nat) :
    DK (@ClassGen.minorTy RState T.I g c x d) :=
  dk_minorTy T h_ipw (dkA_openPis T) (dkA_getAppArgs T) g c x d

/-- **`major` and `motiveTy` with one premise.** -/
theorem dk_major_ipw
    (h_ipw : ∀ (ds : List Handle) (ty : Handle), DK (@instPisWith RState T.I ds ty))
    (g : ClassGen) (c d : Nat) : DK (@ClassGen.major RState T.I g c d) :=
  dk_major T h_ipw (dkA_openPis T) g c d

theorem dk_motiveTy_ipw
    (h_ipw : ∀ (ds : List Handle) (ty : Handle), DK (@instPisWith RState T.I ds ty))
    (g : ClassGen) (c d : Nat) : DK (@ClassGen.motiveTy RState T.I g c d) :=
  dk_motiveTy T h_ipw (dkA_openPis T) g c d

/-- **`ihParts` needs no premise at all** once both walks come from the head. -/
theorem dk_ihParts' (g : ClassGen) (t tele : Nat) (w : Handle) (d : Nat) :
    DK (@ClassGen.ihParts RState T.I g t tele w d) :=
  dk_ihParts T (dkA_openPis T) (dkA_getAppArgs T) g t tele w d
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_ihParts')

theorem dkA_instPisWith (args : List Handle) (e : Handle) : DK (@instPisWith RState T.I args e) :=
  ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_instPisWith T args e

/-- **`prefixBinders` keeps the three declaration numbers, with no premise at all.** The row
`post:declkeep:genRecCheck>prefixBinders`, closed: no tier law, no callee hypothesis, nothing for a caller to
discharge. -/
theorem dk_prefixBinders_closed (g : ClassGen) : DK (@ClassGen.prefixBinders RState T.I g) :=
  dk_prefixBinders_ipw T (dkA_instPisWith T) g

/-- The same in the `DeclFlags` form a caller reads. -/
theorem prefix_binders_decl_closed {g : ClassGen} {σ σ' : RState} {v : Option (List Handle)}
    (h : @ClassGen.prefixBinders RState T.I g σ = .ok (v, σ')) : DeclFlags σ.store σ'.store :=
  dk_prefixBinders_closed T g σ v σ' h

/-- `minorTy`, `major` and `motiveTy` premise-free too, for the rows that reach them on their own. -/
theorem dk_minorTy_closed (g : ClassGen) (c : Nat) (x : ClassCtor) (d : Nat) :
    DK (@ClassGen.minorTy RState T.I g c x d) :=
  dk_minorTy_ipw T (dkA_instPisWith T) g c x d

theorem dk_major_closed (g : ClassGen) (c d : Nat) : DK (@ClassGen.major RState T.I g c d) :=
  dk_major_ipw T (dkA_instPisWith T) g c d

theorem dk_motiveTy_closed (g : ClassGen) (c d : Nat) : DK (@ClassGen.motiveTy RState T.I g c d) :=
  dk_motiveTy_ipw T (dkA_instPisWith T) g c d

scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_prefixBinders_closed)
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_minorTy_closed)
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_major_closed)
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_motiveTy_closed)

end ConLecheX86.Prove.F11.Drv.DeclKeepPBClose
