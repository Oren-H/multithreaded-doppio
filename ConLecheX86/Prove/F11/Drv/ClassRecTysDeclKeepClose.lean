import ConLecheX86.Prove.F11.Drv.ClassRecTysDeclKeep
import ConLecheX86.Prove.F11.Drv.BlockDeclKeepShared

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.Drv.DeclKeepCRTClose

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.DeclKeepA

variable (T : TierI)

/-- `classConstOk` with no premise but the law. -/
theorem dk_classConstOk' (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV) (cv : CValH) :
    DK (@classConstOk RState T.I mode fe cv) :=
  DeclKeepCRT.dk_classConstOk T hT
    (DeclKeepCRT.dk_litShapeOk T)
    (DeclKeepShared.dk_allLevelParamsDefined T)
    (DeclKeepShared.dk_constsResolveFFast T) mode fe cv

theorem dk_classRecTysOk' (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV) (g : ClassGen)
    (k : Nat) (rcs : List RecShape) (cvs : List CValH) (cs : List Nat) :
    DK (@classRecTysOk RState T.I mode fe g k rcs cvs cs) :=
  DeclKeepCRT.dk_classRecTysOk T hT
    (DeclKeepShared.dk_instPisWith T)
    (DeclKeepCRT.dk_litShapeOk T)
    (DeclKeepShared.dk_allLevelParamsDefined T)
    (DeclKeepShared.dk_constsResolveFFast T) mode fe g k rcs cvs cs

/-- The same in the `DeclFlags` form a caller reads. -/
theorem class_rec_tys_ok_decl' (hT : KeepsFlags T) {mode : ConLeche.CheckMode} {fe : EnvV} {g : ClassGen}
    {k : Nat} {rcs : List RecShape} {cvs : List CValH} {cs : List Nat} {σ σ' : RState} {v : List CValH}
    (h : @classRecTysOk RState T.I mode fe g k rcs cvs cs σ = .ok (v, σ')) : DeclFlags σ.store σ'.store :=
  dk_classRecTysOk' T hT mode fe g k rcs cvs cs σ v σ' h

end ConLecheX86.Prove.F11.Drv.DeclKeepCRTClose
