import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.Store.GenMk2
import ConLecheX86.F2.Prove.Store.GenFixProof2
import ConLecheX86.F2.Prove.Store.GenMkLit2
import ConLecheX86.F2.Prove.Store.GenFix0Proof2
import ConLecheX86.F2.Prove.Store.GenMkLit2Text
import ConLecheX86.F2.Prove.Store.GenFix0Proof2Text

open Kraken.X64

open X86WP X86WP.Mech

namespace ConLecheX86.F2.Prove.Store.GenMk

variable [XHost]

theorem st_mk_sort_meets_d10 {k kf : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_sort k)
    (hkf : XInfixAt ConLecheX86.Text.Version37.fn.st_gen_fix kf) :
    ConLecheX86.F2.Prove.Store.MkSort.mkSortC.Meets 0 (Kraken.Labels.label! "st_mk_sort") :=
  st_mk_sort_meets_f2 hk (ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 hkf)

theorem st_mk_const_meets_d10 {k kf : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_const k)
    (hkf : XInfixAt ConLecheX86.Text.Version37.fn.st_gen_fix kf) :
    ConLecheX86.F2.Prove.Store.MkConst.mkConstC.Meets 0 (Kraken.Labels.label! "st_mk_const") :=
  st_mk_const_meets_f2 hk (ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 hkf)

theorem st_mk_fvar_meets_d10 {k kf : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_fvar k)
    (hkf : XInfixAt ConLecheX86.Text.Version37.fn.st_gen_fix kf) :
    ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar") :=
  st_mk_fvar_meets_f2 hk (ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 hkf)

theorem st_mk_fvar_n_meets_d10 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_fvar k) :
    ConLecheX86.F2.Prove.Store.MkFVar.mkFVarNC.Meets 0 (Kraken.Labels.label! "st_mk_fvar_n") :=
  st_mk_fvar_n_meets_f2 hk

theorem st_mk_natlit_meets_d10 {k kf : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_natlit k)
    (hkf : XInfixAt ConLecheX86.Text.Version37.fn.st_gen_fix kf) :
    ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets 0 (Kraken.Labels.label! "st_mk_natlit") :=
  ConLecheX86.F2.Prove.Store.GenMkLit.st_mk_natlit_meets_f2 hk
    (ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 hkf)

theorem st_mk_strlit_meets_d10 {k kf : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.st_mk_strlit k)
    (hkf : XInfixAt ConLecheX86.Text.Version37.fn.st_gen_fix kf) :
    ConLecheX86.F2.Prove.Store.MkStrLit.mkStrLitC.Meets 0 (Kraken.Labels.label! "st_mk_strlit") :=
  ConLecheX86.F2.Prove.Store.GenMkLit.st_mk_strlit_meets_f2 hk
    (ConLecheX86.F2.Prove.Store.GenFix.st_gen_fix_meets_f2 hkf)

end ConLecheX86.F2.Prove.Store.GenMk
