import ConLecheX86.F2.Prove.F11.G4T.FormerTy
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFormerTyText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.FSpec
open ConLecheX86.Prove.F11.G4T.FSpec (FyA fySig)
open_if_ns ConLecheX86.Prove.F11.G4T.CtorAt
open_if_ns ConLecheX86.F2.Prove.F11.G4T.CtorAt
open ConLecheX86.Prove.F11.Leaf (ILA KsLoc ftSig FTA IbFrom IbFromAcc EnvListAt)
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink instLPXK ilpSig famTeleXK)
open ConLecheX86.Prove.Env (EnvImg EnvCells CRecAt CRecOK)
open ConLecheX86.F2.Prove.Env (envFindC FindArgs)

namespace ConLecheX86.F2.Prove.F11.G4T.FormerTy

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4T
open ConLecheX86.Prove.F11.G4T.FormerTy
open ConLecheX86.F2.Prove.F11.G4T.Code
variable [XHost] (T : TierI)

theorem ib_class_former_ty_meets_of_out (hout : OutArm T) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_former_ty k)
    (mode : ConLeche.CheckMode) (nB nF nI : Nat) (L : EnvLink T.V) (hfl : FoundLive T.V)
    (hmb : (mkBVarK T nB).Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (hef : envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hft : (famTeleXK T mode L nF).Meets 0 (Kraken.Labels.label! "ib_family_telescope"))
    (hil : (instLPXK T L nI).Meets 0 (Kraken.Labels.label! "inst_lparams")) :
    (formerTyC T mode nB nF nI).Meets 0 (Kraken.Labels.label! "ib_class_former_ty") :=
  formerTy_meets_of_out T hout (IbClassFormerTy.code_eq_text ▸ hk) mode nB nF nI L hfl hmb hef hft hil

end ConLecheX86.F2.Prove.F11.G4T.FormerTy
