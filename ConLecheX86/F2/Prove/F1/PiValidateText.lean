import ConLecheX86.F2.Prove.F1.PiValidate
import ConLecheX86.F2.Prove.F1.PvFlat
import ConLecheX86.F2.Prove.F1.PvAlls
import ConLecheX86.F2.Prove.F1.PvNParams
import ConLecheX86.F2.Prove.F1.PvFlags
import ConLecheX86.F2.Prove.F1.PvUnsafe
import ConLecheX86.F2.Prove.F1.PvRecsRunText
import ConLecheX86.F2.Prove.F1.PvCtorsText

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F1.PiValidate

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.ValLink
open ConLecheX86.Prove.F1.PiValidate (HandlesOK)

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.pi_validate := by rfl

variable [XHost]

theorem pi_validate_meets {k ku kf kn ka ke kl kc kt kr : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.pi_validate k)
    (hku : XInfixAt ConLecheX86.Text.F2.fn.pv_unsafe ku)
    (hkf : XInfixAt ConLecheX86.Text.F2.fn.pv_flags kf)
    (hkn : XInfixAt ConLecheX86.Text.F2.fn.pv_nparams kn)
    (hka : XInfixAt ConLecheX86.Text.F2.fn.pv_alls ka)
    (hke : XInfixAt ConLecheX86.Text.F2.fn.pv_names_eq ke)
    (hkl : XInfixAt ConLecheX86.Text.F2.fn.pv_flat kl)
    (hkc : XInfixAt ConLecheX86.Text.F2.fn.pv_ctors kc)
    (hkt : XInfixAt ConLecheX86.Text.F2.fn.pv_tele kt)
    (hkr : XInfixAt ConLecheX86.Text.F2.fn.pv_recs kr) :
    piValidateC.Meets D (Kraken.Labels.label! "pi_validate") :=
  piValidate_meets_code (code_eq_text ▸ hk) (ConLecheX86.F2.Prove.F1.PvUnsafe.pv_unsafe_meets hku)
    (ConLecheX86.F2.Prove.F1.PvFlags.pv_flags_meets hkf) (ConLecheX86.F2.Prove.F1.PvNParams.pv_nparams_meets hkn)
    (ConLecheX86.F2.Prove.F1.PvAlls.pv_alls_meets hka hke) (ConLecheX86.F2.Prove.F1.PvFlat.pv_flat_meets hkl)
    (ConLecheX86.F2.Prove.F1.PvCtors.pv_ctors_meets hkc hkt) (ConLecheX86.F2.Prove.F1.PvRecs.pv_recs_meets hkr hkt)

end ConLecheX86.F2.Prove.F1.PiValidate
