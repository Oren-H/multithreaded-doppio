import ConLecheX86Text.Version29
import ConLecheX86.F2.Prove.Store.MkLSucc2
import ConLecheX86.F2.Prove.Store.MkLMax2
import ConLecheX86.F2.Prove.Store.MkLIMax2
import ConLecheX86.F2.Prove.Store.MkLParam2
import ConLecheX86.F2.Prove.Store.MkNStr2
import ConLecheX86.F2.Prove.Store.MkNNum2
import ConLecheX86.F2.Prove.Store.GenFixProof2
import ConLecheX86.F2.Prove.Store.GenFix0Proof2
import ConLecheX86.F2.Prove.Store.MkNNum2Text
import ConLecheX86.F2.Prove.Store.MkNStr2Text
import ConLecheX86.F2.Prove.Store.MkLParam2Text
import ConLecheX86.F2.Prove.Store.MkLIMax2Text
import ConLecheX86.F2.Prove.Store.MkLMax2Text
import ConLecheX86.F2.Prove.Store.MkLSucc2Text
import ConLecheX86.F2.Prove.Store.GenFix0Proof2Text

open Kraken.X64

open X86WP X86WP.Mech
open ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkLSucc

variable [XHost]

theorem st_mk_lsucc_meets_full {k kf : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.st_mk_lsucc k)
    (hkf : XInfixAt ConLecheX86.Text.Version29.fn.st_gen_fix kf) :
    mkLSuccC.Meets 0 (Kraken.Labels.label! "st_mk_lsucc") :=
  st_mk_lsucc_meets hk (ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 hkf)

end ConLecheX86.F2.Prove.Store.MkLSucc

namespace ConLecheX86.F2.Prove.Store.MkLMax

variable [XHost]

theorem st_mk_lmax_meets_full {k kf : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.st_mk_lmax k)
    (hkf : XInfixAt ConLecheX86.Text.Version29.fn.st_gen_fix kf) :
    mkLMaxC.Meets 0 (Kraken.Labels.label! "st_mk_lmax") :=
  st_mk_lmax_meets hk (ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 hkf)

end ConLecheX86.F2.Prove.Store.MkLMax

namespace ConLecheX86.F2.Prove.Store.MkLIMax

variable [XHost]

theorem st_mk_limax_meets_full {k kf : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.st_mk_limax k)
    (hkf : XInfixAt ConLecheX86.Text.Version29.fn.st_gen_fix kf) :
    mkLIMaxC.Meets 0 (Kraken.Labels.label! "st_mk_limax") :=
  st_mk_limax_meets hk (ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 hkf)

end ConLecheX86.F2.Prove.Store.MkLIMax

namespace ConLecheX86.F2.Prove.Store.MkLParam

variable [XHost]

theorem st_mk_lparam_meets_full {k kf : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.st_mk_lparam k)
    (hkf : XInfixAt ConLecheX86.Text.Version29.fn.st_gen_fix kf) :
    mkLParamC.Meets 0 (Kraken.Labels.label! "st_mk_lparam") :=
  st_mk_lparam_meets hk (ConLecheX86.F2.Prove.Store.GenFix.st_gen_fix_meets_f2 hkf)

end ConLecheX86.F2.Prove.Store.MkLParam

namespace ConLecheX86.F2.Prove.Store.MkNStr

variable [XHost]

theorem st_mk_nstr_meets_full {k kf : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.st_mk_nstr k)
    (hkf : XInfixAt ConLecheX86.Text.Version29.fn.st_gen_fix kf) :
    mkNStrC.Meets 0 (Kraken.Labels.label! "st_mk_nstr") :=
  st_mk_nstr_meets hk (ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 hkf)

end ConLecheX86.F2.Prove.Store.MkNStr

namespace ConLecheX86.F2.Prove.Store.MkNNum

variable [XHost]

theorem st_mk_nnum_meets_full {k kf : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.st_mk_nnum k)
    (hkf : XInfixAt ConLecheX86.Text.Version29.fn.st_gen_fix kf) :
    mkNNumC.Meets 0 (Kraken.Labels.label! "st_mk_nnum") :=
  st_mk_nnum_meets hk (ConLecheX86.F2.Prove.Store.GenFix.st_gen_fix_meets_f2 hkf)

end ConLecheX86.F2.Prove.Store.MkNNum
