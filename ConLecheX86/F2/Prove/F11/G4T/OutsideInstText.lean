import ConLecheX86.F2.Prove.F11.G4T.OutsideInst
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetOutsideInstText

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
open ConLecheX86.Prove.F11.G4T.FSpec (OiA resNS oiSig)
open ConLecheX86.F2.Prove.F11.G4T.CtorAt (viewLs_ok ls_facts KRest kcells_eq addr_ls4)
open ConLecheX86.Prove.F11.G4T.CtorAt (zx32_toNat cnt_toNat min_ult_false min_ult_true)
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink instLPXK ilpSig famTeleXK ftXA)
open ConLecheX86.Prove.F11.Leaf (ILA KsLoc ftSig FTA IbFrom IbFromAcc EnvListAt)
open ConLecheX86.F2.Prove.Env (envFindC FindArgs)
open ConLecheX86.Prove.Env (EnvImg EnvCells CRecAt CRecOK kindOf KindAt ListAt u32At)
open ConLecheX86.Link.Ind ConLecheX86.Link.Ind.Facts
open ConLecheX86.F2.Prove.F11.G4T.OutsideInstEntryAux

namespace ConLecheX86.F2.Prove.F11.G4T.OutsideInst

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4T
open_if_ns ConLecheX86.F2.Prove.F11.G4T.Code
variable [XHost] (T : ConLecheX86.F2.Prove.F11.TierI)

/-- **`ib_target_outside_inst` meets its contract (THE RESULT).** -/
theorem ib_target_outside_inst_meets_text {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_target_outside_inst k)
    (mode : ConLeche.CheckMode) (nF nI nP : Nat) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)
    (hfl : FoundLive T.V)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hft : (ConLecheX86.F2.Prove.F11.Leaf.famTeleXK T mode L nF).Meets 0 (Kraken.Labels.label! "ib_family_telescope"))
    (hil : (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T L nI).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hip : (InstPis.ipwEC T nP).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with"))
    (hpb : (@ConLecheX86.F2.Prove.F11.G0.piBindersC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_pi_binders"))
    :
    (outsideInstC T mode nF nI nP).Meets 0 (Kraken.Labels.label! "ib_target_outside_inst") :=
  outsideInst_meets_code T (IbTargetOutsideInst.code_eq_text ▸ hk) mode nF nI nP L hfl hef hft hil hip hpb

end ConLecheX86.F2.Prove.F11.G4T.OutsideInst
