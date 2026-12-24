import ConLecheX86Text.Version37
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Values.PartF2C3
import ConLecheX86.F2.Prove.Store.GenFixProof2
import ConLecheX86.F2.Prove.Store.GenMk2
import ConLecheX86.F2.Prove.Store.GenMkLit2
import ConLecheX86.F2.Prove.Store.MkLSucc2
import ConLecheX86.F2.Prove.Store.MkLMax2
import ConLecheX86.F2.Prove.Store.MkLIMax2
import ConLecheX86.F2.Prove.Store.MkLParam2
import ConLecheX86.F2.Prove.Store.MkNStr2
import ConLecheX86.F2.Prove.Store.MkNNum2
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.MkLet2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.Store.GenFix0Proof2
import ConLecheX86.F2.Prove.Store.MkLamText
import ConLecheX86.F2.Prove.Store.MkNNum2Text
import ConLecheX86.F2.Prove.Store.MkNStr2Text
import ConLecheX86.F2.Prove.Store.MkLParam2Text
import ConLecheX86.F2.Prove.Store.MkLIMax2Text
import ConLecheX86.F2.Prove.Store.MkLMax2Text
import ConLecheX86.F2.Prove.Store.MkLSucc2Text
import ConLecheX86.F2.Prove.Store.MkProj2Text
import ConLecheX86.F2.Prove.Store.MkBVar2Text
import ConLecheX86.F2.Prove.Store.MkApp2Text
import ConLecheX86.F2.Prove.Store.GenMkLit2Text
import ConLecheX86.F2.Prove.Store.GenFix0Proof2Text
import ConLecheX86.F2.Prove.F10.Mk0Text

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Values.F2C3

universe u

theorem st_mk_fvar_c3 {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_fvar k) :
    ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar") :=
  (ConLecheX86.Compose.HostOf.placed (ro := ro)
      ConLecheX86.F2.Compose.Values.PartF2C3.inf3_st_gen_fix_d10).elim fun _ hg =>
    ConLecheX86.F2.Prove.Store.GenMk.st_mk_fvar_meets_f2 hk (ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 hg)

theorem st_mk_lsucc_c3 {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lsucc k) :
    ConLecheX86.F2.Prove.Store.MkLSucc.mkLSuccC.Meets 0 (Kraken.Labels.label! "st_mk_lsucc") :=
  (ConLecheX86.Compose.HostOf.placed (ro := ro)
      ConLecheX86.F2.Compose.Values.PartF2C3.inf3_st_gen_fix_d10).elim fun _ hg =>
    ConLecheX86.F2.Prove.Store.MkLSucc.st_mk_lsucc_meets hk (ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 hg)

theorem st_mk_lmax_c3 {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lmax k) :
    ConLecheX86.F2.Prove.Store.MkLMax.mkLMaxC.Meets 0 (Kraken.Labels.label! "st_mk_lmax") :=
  (ConLecheX86.Compose.HostOf.placed (ro := ro)
      ConLecheX86.F2.Compose.Values.PartF2C3.inf3_st_gen_fix_d10).elim fun _ hg =>
    ConLecheX86.F2.Prove.Store.MkLMax.st_mk_lmax_meets hk (ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 hg)

theorem st_mk_limax_c3 {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_limax k) :
    ConLecheX86.F2.Prove.Store.MkLIMax.mkLIMaxC.Meets 0 (Kraken.Labels.label! "st_mk_limax") :=
  (ConLecheX86.Compose.HostOf.placed (ro := ro)
      ConLecheX86.F2.Compose.Values.PartF2C3.inf3_st_gen_fix_d10).elim fun _ hg =>
    ConLecheX86.F2.Prove.Store.MkLIMax.st_mk_limax_meets hk (ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 hg)

theorem st_mk_lparam_c3 {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.st_mk_lparam k) :
    ConLecheX86.F2.Prove.Store.MkLParam.mkLParamC.Meets 0 (Kraken.Labels.label! "st_mk_lparam") :=
  (ConLecheX86.Compose.HostOf.placed (ro := ro)
      ConLecheX86.F2.Compose.Values.PartF2C3.inf3_st_gen_fix_d10).elim fun _ hg =>
    ConLecheX86.F2.Prove.Store.MkLParam.st_mk_lparam_meets hk (ConLecheX86.F2.Prove.Store.GenFix.st_gen_fix_meets_f2 hg)

theorem st_mk_lzero_c3 {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lzero k) :
    ConLecheX86.F2.Prove.F10.Mk0.mkLZeroC.Meets 0 (Kraken.Labels.label! "st_mk_lzero") :=
  (ConLecheX86.Compose.HostOf.placed (ro := ro)
      ConLecheX86.F2.Compose.Values.PartF2C3.inf3_st_gen_fix_d10).elim fun _ hg =>
    ConLecheX86.F2.Prove.F10.Mk0.st_mk_lzero_meets hk (ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 hg)

theorem st_mk_bvar_c3 {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar k) :
    ConLecheX86.F2.Prove.Store.MkBVar.mkBVarC.Meets 0 (Kraken.Labels.label! "st_mk_bvar") :=
  ConLecheX86.F2.Prove.Store.MkBVar.st_mk_bvar_meets_f2 hk

theorem st_mk_proj_c3 {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k) :
    ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 (Kraken.Labels.label! "st_mk_proj") :=
  ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 hk

end ConLecheX86.F2.Compose.Values.F2C3
