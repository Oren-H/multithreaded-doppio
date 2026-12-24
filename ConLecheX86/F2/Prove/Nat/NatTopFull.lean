import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.Nat.NatTop
import ConLecheX86.F2.Prove.Store.GenVarProof2
import ConLecheX86.F2.Prove.Store.GenVarProof2Text

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Nat.Top

variable [XHost]

theorem nat_succ_meets_full {k ka kv km kn kf kb kgv : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_succ k)
    (hka : XInfixAt ConLecheX86.Text.Version26.fn.pilot_nat_add ka)
    (hkv : XInfixAt ConLecheX86.Text.F2.fn.nat_view kv)
    (hkm : XInfixAt ConLecheX86.Text.F2.fn.nat_make km)
    (hkn : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_natlit kn)
    (hkf : XInfixAt ConLecheX86.Text.Version26.fn.st_gen_fix kf)
    (hkb : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_bignat kb)
    (hkgv : XInfixAt ConLecheX86.Text.Version26.fn.st_gen_var kgv) :
    ConLecheX86.F2.Prove.Nat.Node.succC.Meets 32 (Kraken.Labels.label! "nat_succ") :=
  nat_succ_meets_all hk hka hkv hkm hkn hkf hkb (ConLecheX86.F2.Prove.Store.GenVar.st_gen_var_meets_f2 hkgv)

theorem nat_pred_meets_full {k ks kv km kn kf kb kgv : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_succ k)
    (hks : XInfixAt ConLecheX86.Text.Version26.fn.nat_sub ks)
    (hkv : XInfixAt ConLecheX86.Text.F2.fn.nat_view kv)
    (hkm : XInfixAt ConLecheX86.Text.F2.fn.nat_make km)
    (hkn : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_natlit kn)
    (hkf : XInfixAt ConLecheX86.Text.Version26.fn.st_gen_fix kf)
    (hkb : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_bignat kb)
    (hkgv : XInfixAt ConLecheX86.Text.Version26.fn.st_gen_var kgv) :
    ConLecheX86.F2.Prove.Nat.Node.predC.Meets 32 (Kraken.Labels.label! "nat_pred") :=
  nat_pred_meets_all hk hks hkv hkm hkn hkf hkb (ConLecheX86.F2.Prove.Store.GenVar.st_gen_var_meets_f2 hkgv)

theorem nat_binop_meets_full {k kbg kv ka ks ksq km kd kan kor kx kc ksl ksr kg kp kmk kn kf kb kgv : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_binop k)
    (hkbg : XInfixAt ConLecheX86.Text.Version26.fn.nat_big kbg)
    (hkv : XInfixAt ConLecheX86.Text.F2.fn.nat_view kv)
    (hka : XInfixAt ConLecheX86.Text.Version26.fn.pilot_nat_add ka)
    (hks : XInfixAt ConLecheX86.Text.Version26.fn.nat_sub ks)
    (hksq : XInfixAt ConLecheX86.Text.Version26.fn.nat_sqr ksq)
    (hkm : XInfixAt ConLecheX86.Text.Version26.fn.nat_mul km)
    (hkd : XInfixAt ConLecheX86.Text.Version26.fn.nat_divmod kd)
    (hkan : XInfixAt ConLecheX86.Text.Version26.fn.nat_and kan)
    (hkor : XInfixAt ConLecheX86.Text.Version26.fn.nat_or kor)
    (hkx : XInfixAt ConLecheX86.Text.Version26.fn.nat_xor kx)
    (hkc : XInfixAt ConLecheX86.Text.F2.fn.nat_cmp kc)
    (hksl : XInfixAt ConLecheX86.Text.F2.fn.nat_shl ksl)
    (hksr : XInfixAt ConLecheX86.Text.Version26.fn.nat_shr ksr)
    (hkg : XInfixAt ConLecheX86.Text.F2.fn.nat_gcd_limbs kg)
    (hkp : XInfixAt ConLecheX86.Text.Version26.fn.nat_pow_limbs kp)
    (hkmk : XInfixAt ConLecheX86.Text.F2.fn.nat_make kmk)
    (hkn : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_natlit kn)
    (hkf : XInfixAt ConLecheX86.Text.Version26.fn.st_gen_fix kf)
    (hkb : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_bignat kb)
    (hkgv : XInfixAt ConLecheX86.Text.Version26.fn.st_gen_var kgv) :
    ConLecheX86.F2.Prove.Nat.Node.binopC.Meets 136 (Kraken.Labels.label! "nat_binop") :=
  nat_binop_meets_placed hk hkbg hkv hka hks hksq hkm hkd hkan hkor hkx hkc hksl hksr hkg hkp hkmk hkn hkf hkb
    (ConLecheX86.F2.Prove.Store.GenVar.st_gen_var_meets_f2 hkgv)

end ConLecheX86.F2.Prove.Nat.Top
