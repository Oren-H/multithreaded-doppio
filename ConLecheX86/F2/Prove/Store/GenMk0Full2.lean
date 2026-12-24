import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Prove.Store.GenFixProof2
import ConLecheX86.F2.Prove.Store.GenFix0Proof2
import ConLecheX86.F2.Prove.Store.GenFix0Proof2Text
import ConLecheX86.F2.Prove.F10.Mk0Text

open Kraken.X64

open X86WP X86WP.Mech

namespace ConLecheX86.F2.Prove.F10.Mk0

variable [XHost]

theorem st_mk_nanon_meets_full_f2 {k kf : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.st_mk_nanon k)
    (hkf : XInfixAt ConLecheX86.Text.Version30.fn.st_gen_fix kf) :
    mkNAnonC.Meets 0 (Kraken.Labels.label! "st_mk_nanon") :=
  st_mk_nanon_meets hk (ConLecheX86.F2.Prove.Store.GenFix.st_gen_fix_meets_f2 hkf)

theorem st_mk_lzero_meets_full_f2 {k kf : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_lzero k)
    (hkf : XInfixAt ConLecheX86.Text.Version30.fn.st_gen_fix kf) :
    mkLZeroC.Meets 0 (Kraken.Labels.label! "st_mk_lzero") :=
  st_mk_lzero_meets hk (ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 hkf)

end ConLecheX86.F2.Prove.F10.Mk0
