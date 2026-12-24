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

theorem dk_classRecTysOk' (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV) (g : ClassGen)
    (k : Nat) (rcs : List RecShape) (cvs : List CValH) (cs : List Nat) :
    DK (@classRecTysOk RState T.I mode fe g k rcs cvs cs) :=
  DeclKeepCRT.dk_classRecTysOk T hT
    (DeclKeepShared.dk_instPisWith T)
    (DeclKeepCRT.dk_litShapeOk T)
    (DeclKeepShared.dk_allLevelParamsDefined T)
    (DeclKeepShared.dk_constsResolveFFast T) mode fe g k rcs cvs cs

end ConLecheX86.Prove.F11.Drv.DeclKeepCRTClose
