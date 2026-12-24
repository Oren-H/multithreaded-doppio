import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.PinsC16.Compose.Values.F9Pins
import ConLecheX86.F2.Prove.F9.Sg.LiftCheck
import ConLecheX86.F2.Prove.F9.Sg.LiftMake
import ConLecheX86.F2.Prove.F9.Sg.LiftBlk
import ConLecheX86.F2.Prove.F9.Sg.CertGuard
import ConLecheX86.F2.Prove.F9.Sg.CertCheck
import ConLecheX86.F2.Prove.F9.Sg.Try
import ConLecheX86.F2.Prove.F9.Sg.Loop
import ConLecheX86.F2.Prove.PinsC16.Compose.Values.F9PinsText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.Arms (ArmsIR AtDeclR fvLift_of_atDeclR)
open ConLecheX86.F2.Prove.F9.PinsC (PinsCIR defeqDCR inferDCR substConstAllC)
open ConLecheX86.F2.Prove.F9.PinsC.C16 (PinsVIR)
open ConLecheX86.F2.Prove.F9.Sg
open ConLecheX86.F2.Compose.Values.F9Pins.C16

namespace ConLecheX86.F2.Compose.Values.SgGatesOf

variable [XHost] {A : ArmsIR} (T : Tables2)

/-- **`sg_loop` at the arms view `A`**, its chain closed; `T₂` is the tables view of `st_mk_fvar`. -/
theorem loop_of {kL kT kG kC kS kTG kDTG kDTC kS0 : Nat} (S : BitVec 64)
    (hkL : XInfixAt ConLecheX86.F2.Prove.F9.Sg.Loop.code kL)
    (hkT : XInfixAt ConLecheX86.F2.Prove.F9.Sg.Try.code kT)
    (hkG : XInfixAt ConLecheX86.F2.Prove.F9.Sg.Cert.codeGuard kG)
    (hkC : XInfixAt ConLecheX86.F2.Prove.F9.Sg.Cert.codeCheck kC)
    (hkS : XInfixAt ConLecheX86.F2.Prove.F9.Sg.Cert.codeSubst kS)
    (hkTG : XInfixAt ConLecheX86.Text.F2.fn.pin_term_guard kTG)
    (hkDTG : XInfixAt ConLecheX86.Text.F2.fn.dm_tp_guard kDTG)
    (hkDTC : XInfixAt ConLecheX86.Text.F2.fn.dm_tp_check kDTC)
    (hkS0 : XInfixAt ConLecheX86.Text.Version30.fn.subst_const0 kS0)
    (W : BitVec 64) (hP : PinsCIR A T) (hV : PinsVIR A T W) (hTK : TablesKeep2 T)
    (hdw : ∀ st img vi, T.ok st img vi → DeclWordOK2 st img.us)
    (hpj : (ConLecheX86.F2.Prove.F9.PinsC.SCA.mkProjVC2 T).Meets 0 (Kraken.Labels.label! "st_mk_proj"))
    (T₂ : Tables2) (hP₂ : PinsCIR A T₂) (hMF₂ : ConLecheX86.F2.Prove.F9.PinsC.C16.DmCertCheck.MkFQ T₂)
    (hL : Laws A.C) (hAt : AtDeclR A) (hGE : ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin.GrowsExt A)
    (dPV : Nat) (hdPV : dPV ≤ 1024)
    (hEF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hCR : ConLecheX86.F2.Prove.F9.Cr.crTopC.Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hPV : ConLecheX86.F2.Prove.PinsC16.pnVariantEC.Meets dPV (Kraken.Labels.label! "pn_variant"))
    (hWW : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (hSA : (substConstAllC T).Meets 0 (Kraken.Labels.label! "subst_const_all"))
    (hM : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hFV : ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hI : (inferDCR A).Meets 0 (Kraken.Labels.label! "infer"))
    (hD : (defeqDCR A).Meets 0 (Kraken.Labels.label! "defeq")) :
    (loopA A S).Meets 0 (Kraken.Labels.label! "sg_loop") := by
  have hFL : ConLecheX86.F2.Prove.F9.PinsC.C16.DmCertCheck.FvLiftR A := fvLift_of_atDeclR (A := A) hAt
  have hTGA : (termGuardA A).Meets 0 (Kraken.Labels.label! "pin_term_guard") :=
    termGuardA_of hP (termGuard_val T hkTG hCR)
  have hSS : (sgSubstA A).Meets 0 (Kraken.Labels.label! "sg_subst") :=
    sg_subst_meets A hkS (substA_of hP hL (substConst0_val T hkS0 hTK hdw hpj hM))
  have hCG : (certGuardA A).Meets 0 (Kraken.Labels.label! "sg_cert_guard") :=
    sg_cert_guard_meets hkG hP hL hFL hGE hTGA (resolvesA_of hP (crC_val T hCR)) hSS
  have hCC : (certCheckA A).Meets 0 (Kraken.Labels.label! "sg_cert_check") :=
    sg_cert_check_meets hkC hP hL hFL hSS (fvarA_of hP₂ hL hMF₂ hFV)
      (appA_of hP hL hTK (ConLecheX86.F2.Prove.F9.PinsC.C16.DmCertCheck.mkQ_all T) hM) hI hD
  have hTry : (tryA A W S).Meets 0 (Kraken.Labels.label! "sg_try") :=
    sg_try_meets A hkT W S hP hV hFL hGE hCG hCC (tpGuardA_of hP hV T.noro (dmTpGuard_val T hkDTG hEF hCR))
      (tpCheckA_of (dmTpCheck_val T hkDTC W hP hV hAt hEF hD)) hTGA hD
  exact sg_loop_meets A hkL T W S hP hV hL hFL hGE dPV hdPV hPV hWW hSA hTry

end ConLecheX86.F2.Compose.Values.SgGatesOf
