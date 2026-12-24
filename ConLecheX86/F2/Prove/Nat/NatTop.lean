import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.Nat.Binop
import ConLecheX86.F2.Prove.Nat.FromDec
import ConLecheX86.F2.Prove.Nat.SuccPred
import ConLecheX86.F2.Prove.Nat.View
import ConLecheX86.F2.Prove.Nat.MakeMeets
import ConLecheX86.F2.Prove.Nat.MakePlaced
import ConLecheX86.F2.Prove.Nat.GcdLimbs
import ConLecheX86.F2.Prove.Nat.PowLimbs
import ConLecheX86.F2.Prove.Nat.SqrText
import ConLecheX86.F2.Prove.Nat.Divmod
import ConLecheX86.F2.Prove.Nat.Mul
import ConLecheX86.F2.Prove.Nat.Mul1Add
import ConLecheX86.F2.Prove.Nat.Sub
import ConLecheX86.F2.Prove.Nat.And
import ConLecheX86.F2.Prove.Nat.Or
import ConLecheX86.F2.Prove.Nat.Xor
import ConLecheX86.F2.Prove.Nat.Cmp
import ConLecheX86.F2.Prove.Nat.Shl
import ConLecheX86.F2.Prove.Nat.Shr
import ConLecheX86.F2.Prove.Nat.Big
import ConLecheX86.F2.Pilot.NatAdd
import ConLecheX86.F2.Prove.Store.GenMkLit2
import ConLecheX86.F2.Prove.Store.GenChunkMk2
import ConLecheX86.F2.Prove.Store.GenChunkMkPlaced2
import ConLecheX86.F2.Prove.Store.GenFixProof2
import X86WP.Mech.Conseq
import ConLecheX86.Prove.Store.GenChunkMk
import ConLecheX86.Prove.Store.GenVarProof
import ConLecheX86.F2.Prove.Store.GenFix0Proof2
import ConLecheX86.F2.Prove.Store.GenChunkMkPlaced2Text
import ConLecheX86.F2.Prove.Nat.BigText
import ConLecheX86.F2.Prove.Nat.SubText
import ConLecheX86.F2.Prove.Nat.MulText
import ConLecheX86.F2.Prove.Nat.MakePlacedText
import ConLecheX86.F2.Prove.Nat.MakeMeetsText
import ConLecheX86.F2.Prove.Nat.SuccPredText
import ConLecheX86.F2.Prove.Nat.FromDecText
import ConLecheX86.F2.Prove.Nat.BinopText
import ConLecheX86.F2.Prove.Store.GenMkLit2Text
import ConLecheX86.F2.Prove.Store.GenFix0Proof2Text
import ConLecheX86.F2.Prove.Nat.ViewText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Nat.Top

variable [XHost]

theorem mkNatLit_at {kn kf : Nat} (hkn : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_natlit kn)
    (hkf : XInfixAt ConLecheX86.Text.Version26.fn.st_gen_fix kf) (dg : Nat) (hdg : dg < 2 ^ 64) :
    ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets dg (Kraken.Labels.label! "st_mk_natlit") :=
  Contract.Meets.mono_room
    (ConLecheX86.F2.Prove.Store.GenMkLit.st_mk_natlit_meets_f2 hkn
      (ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 hkf)) (Nat.zero_le _) hdg

theorem view_at {kv : Nat} (hkv : XInfixAt ConLecheX86.Text.F2.fn.nat_view kv) (dg : Nat)
    (hdg : dg < 2 ^ 64) : ConLecheX86.F2.Prove.Nat.View.viewC.Meets dg (Kraken.Labels.label! "nat_view") :=
  Contract.Meets.mono_room (ConLecheX86.F2.Prove.Nat.View.nat_view_meets_f2 hkv) (Nat.zero_le _) hdg

theorem nat_binop_meets_mk {k kn kf : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_binop k)
    (hkn : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_natlit kn)
    (hkf : XInfixAt ConLecheX86.Text.Version26.fn.st_gen_fix kf) (dg : Nat) (hdg : dg + 16 < 2 ^ 64)
    (hbig : ConLecheX86.F2.Prove.Nat.Node.binopC.Meets dg (Kraken.Labels.label! "nat_big")) :
    ConLecheX86.F2.Prove.Nat.Node.binopC.Meets (dg + 16) (Kraken.Labels.label! "nat_binop") :=
  ConLecheX86.F2.Prove.Nat.Binop.nat_binop_meets_f2 hk dg hdg (mkNatLit_at hkn hkf dg (by omega)) hbig

theorem mkBigNat_at {kb : Nat} (hkb : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_bignat kb)
    (hgv : ConLecheX86.F2.Prove.Store.GenVar.genVarC.Meets 0 (Kraken.Labels.label! "st_gen_var")) (dg : Nat)
    (hdg : dg < 2 ^ 64) :
    ConLecheX86.F2.Prove.Store.MkBigNat.mkBigNatC.Meets dg (Kraken.Labels.label! "st_mk_bignat") :=
  Contract.Meets.mono_room (ConLecheX86.F2.Prove.Store.GenChunkMk.st_mk_bignat_meets_f2 hkb hgv)
    (Nat.zero_le _) hdg

/-- `st_mk_bignat` for limbs in their place (`mkBigNatGC true`), at every room below `2^64`, given `st_gen_var`'s
contract. -/
theorem mkBigNatPlaced_at {kb : Nat} (hkb : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_bignat kb)
    (hgv : ConLecheX86.F2.Prove.Store.GenVar.genVarC.Meets 0 (Kraken.Labels.label! "st_gen_var")) (dg : Nat)
    (hdg : dg < 2 ^ 64) :
    (ConLecheX86.F2.Prove.Store.MkBigNat.mkBigNatGC true).Meets dg (Kraken.Labels.label! "st_mk_bignat") :=
  Contract.Meets.mono_room (ConLecheX86.F2.Prove.Store.GenChunkMk.st_mk_bignat_placed_meets_f2 hkb hgv)
    (Nat.zero_le _) hdg

theorem nat_make_meets_all {k kn kf kb : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_make k)
    (hkn : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_natlit kn)
    (hkf : XInfixAt ConLecheX86.Text.Version26.fn.st_gen_fix kf)
    (hkb : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_bignat kb)
    (hgv : ConLecheX86.F2.Prove.Store.GenVar.genVarC.Meets 0 (Kraken.Labels.label! "st_gen_var")) :
    ConLecheX86.F2.Prove.Nat.Make.makeC.Meets 16 (Kraken.Labels.label! "nat_make") :=
  ConLecheX86.F2.Prove.Nat.Make.nat_make_meets_f2 hk 0 (by decide) (mkNatLit_at hkn hkf 0 (by decide))
    (mkBigNat_at hkb hgv 0 (by decide))

theorem nat_make_placed_meets_all {k kn kf kb : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_make k)
    (hkn : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_natlit kn)
    (hkf : XInfixAt ConLecheX86.Text.Version26.fn.st_gen_fix kf)
    (hkb : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_bignat kb)
    (hgv : ConLecheX86.F2.Prove.Store.GenVar.genVarC.Meets 0 (Kraken.Labels.label! "st_gen_var")) :
    ConLecheX86.F2.Prove.Nat.Make.makePlacedC.Meets 16 (Kraken.Labels.label! "nat_make") :=
  ConLecheX86.F2.Prove.Nat.Make.nat_make_placed_meets_f2 hk 0 (by decide) (mkNatLit_at hkn hkf 0 (by decide))
    (mkBigNatPlaced_at hkb hgv 0 (by decide))

/-- **`nat_gcd_limbs` meets `gcdC` at room 72**, every callee proved (`nat_divmod` takes 8, `pilot_nat_add` none). -/
theorem nat_gcd_limbs_meets_all {k ka kd : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_gcd_limbs k)
    (hka : XInfixAt ConLecheX86.Text.Version26.fn.pilot_nat_add ka)
    (hkd : XInfixAt ConLecheX86.Text.Version26.fn.nat_divmod kd) :
    ConLecheX86.Prove.Nat.GcdLimbs.gcdC.Meets 72 (Kraken.Labels.label! "nat_gcd_limbs") :=
  ConLecheX86.F2.Prove.Nat.GcdLimbs.nat_gcd_limbs_meets_f2 hk 8 (by decide)
    (Contract.Meets.mono_room (ConLecheX86.F2.Pilot.pilot_nat_add_meets_f2 hka) (by decide) (by decide))
    (Contract.Meets.mono_room (ConLecheX86.F2.Prove.Nat.Divmod.nat_divmod_meets_f2 hkd) (by decide) (by decide))

/-- **`nat_pow_limbs` meets `powC` at room 72**, every callee proved (`nat_mul` takes 8, `nat_sqr` and `pilot_nat_add` none). -/
theorem nat_pow_limbs_meets_all {k ka ksq km : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.nat_pow_limbs k)
    (hka : XInfixAt ConLecheX86.Text.Version26.fn.pilot_nat_add ka)
    (hksq : XInfixAt ConLecheX86.Text.Version26.fn.nat_sqr ksq)
    (hkm : XInfixAt ConLecheX86.Text.Version26.fn.nat_mul km) :
    ConLecheX86.Prove.Nat.PowLimbs.powC.Meets 72 (Kraken.Labels.label! "nat_pow_limbs") :=
  ConLecheX86.F2.Prove.Nat.PowLimbs.nat_pow_limbs_meets_f2 hk 8 (by decide)
    (Contract.Meets.mono_room (ConLecheX86.F2.Pilot.pilot_nat_add_meets_f2 hka) (by decide) (by decide))
    (Contract.Meets.mono_room (ConLecheX86.F2.Prove.Nat.Sqr.nat_sqr_meets_text hksq) (by decide) (by decide))
    (ConLecheX86.F2.Prove.Nat.Mul.nat_mul_meets_text hkm)

theorem nat_succ_meets_all {k ka kv km kn kf kb : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_succ k)
    (hka : XInfixAt ConLecheX86.Text.Version26.fn.pilot_nat_add ka)
    (hkv : XInfixAt ConLecheX86.Text.F2.fn.nat_view kv)
    (hkm : XInfixAt ConLecheX86.Text.F2.fn.nat_make km)
    (hkn : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_natlit kn)
    (hkf : XInfixAt ConLecheX86.Text.Version26.fn.st_gen_fix kf)
    (hkb : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_bignat kb)
    (hgv : ConLecheX86.F2.Prove.Store.GenVar.genVarC.Meets 0 (Kraken.Labels.label! "st_gen_var")) :
    ConLecheX86.F2.Prove.Nat.Node.succC.Meets 32 (Kraken.Labels.label! "nat_succ") :=
  ConLecheX86.F2.Prove.Nat.SuccPred.nat_succ_meets_f2 hk 16 (by decide) (view_at hkv 16 (by decide))
    (Contract.Meets.mono_room (ConLecheX86.F2.Pilot.pilot_nat_add_meets_f2 hka) (by decide) (by decide))
    (nat_make_meets_all hkm hkn hkf hkb hgv) (mkNatLit_at hkn hkf 16 (by decide))

theorem nat_pred_meets_all {k ks kv km kn kf kb : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_succ k)
    (hks : XInfixAt ConLecheX86.Text.Version26.fn.nat_sub ks)
    (hkv : XInfixAt ConLecheX86.Text.F2.fn.nat_view kv)
    (hkm : XInfixAt ConLecheX86.Text.F2.fn.nat_make km)
    (hkn : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_natlit kn)
    (hkf : XInfixAt ConLecheX86.Text.Version26.fn.st_gen_fix kf)
    (hkb : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_bignat kb)
    (hgv : ConLecheX86.F2.Prove.Store.GenVar.genVarC.Meets 0 (Kraken.Labels.label! "st_gen_var")) :
    ConLecheX86.F2.Prove.Nat.Node.predC.Meets 32 (Kraken.Labels.label! "nat_pred") :=
  ConLecheX86.F2.Prove.Nat.SuccPred.nat_pred_meets_f2 hk 16 (by decide) (view_at hkv 16 (by decide))
    (Contract.Meets.mono_room (ConLecheX86.F2.Prove.Nat.Sub.nat_sub_meets_f2 hks) (by decide) (by decide))
    (nat_make_meets_all hkm hkn hkf hkb hgv) (mkNatLit_at hkn hkf 16 (by decide))

theorem nat_from_dec_meets_all {k ki km kn kf kb : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_from_dec k)
    (hki : XInfixAt ConLecheX86.Text.F2.fn.nat_mul1add ki)
    (hkm : XInfixAt ConLecheX86.Text.F2.fn.nat_make km)
    (hkn : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_natlit kn)
    (hkf : XInfixAt ConLecheX86.Text.Version26.fn.st_gen_fix kf)
    (hkb : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_bignat kb)
    (hgv : ConLecheX86.F2.Prove.Store.GenVar.genVarC.Meets 0 (Kraken.Labels.label! "st_gen_var")) :
    ConLecheX86.F2.Prove.Nat.Node.fromDecC.Meets 48 (Kraken.Labels.label! "nat_from_dec") :=
  ConLecheX86.F2.Prove.Nat.FromDec.nat_from_dec_meets_f2 hk 16 (by decide)
    (Contract.Meets.mono_room (ConLecheX86.F2.Prove.Nat.Mul1Add.nat_mul1add_inplace_meets_f2 hki) (by decide)
      (by decide))
    (nat_make_meets_all hkm hkn hkf hkb hgv) (mkNatLit_at hkn hkf 16 (by decide))

theorem nat_big_meets_placed {k kv ka ks ksq km kd kan kor kx kc ksl ksr kg kp kmk kn kf kb : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version26.fn.nat_big k)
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
    (hgv : ConLecheX86.F2.Prove.Store.GenVar.genVarC.Meets 0 (Kraken.Labels.label! "st_gen_var")) :
    ConLecheX86.F2.Prove.Nat.Node.binopC.Meets 120 (Kraken.Labels.label! "nat_big") :=
  ConLecheX86.F2.Prove.Nat.Big.nat_big_meets_f2 hk 72 (by decide) (view_at hkv 72 (by decide))
    (Contract.Meets.mono_room (ConLecheX86.F2.Pilot.pilot_nat_add_meets_f2 hka) (by decide) (by decide))
    (Contract.Meets.mono_room (ConLecheX86.F2.Prove.Nat.Sub.nat_sub_meets_f2 hks) (by decide) (by decide))
    (Contract.Meets.mono_room (ConLecheX86.F2.Prove.Nat.Mul.nat_mul_meets_text hkm) (by decide) (by decide))
    (Contract.Meets.mono_room (ConLecheX86.F2.Prove.Nat.Divmod.nat_divmod_meets_f2 hkd) (by decide) (by decide))
    (Contract.Meets.mono_room (ConLecheX86.F2.Prove.Nat.And.nat_and_meets_f2 hkan) (by decide) (by decide))
    (Contract.Meets.mono_room (ConLecheX86.F2.Prove.Nat.Or.nat_or_meets_f2 hkor) (by decide) (by decide))
    (Contract.Meets.mono_room (ConLecheX86.F2.Prove.Nat.Xor.nat_xor_meets_f2 hkx) (by decide) (by decide))
    (Contract.Meets.mono_room (ConLecheX86.F2.Prove.Nat.Cmp.nat_cmp_meets_f2 hkc) (by decide) (by decide))
    (Contract.Meets.mono_room (ConLecheX86.F2.Prove.Nat.Shl.nat_shl_meets_f2 hksl) (by decide) (by decide))
    (Contract.Meets.mono_room (ConLecheX86.F2.Prove.Nat.Shr.nat_shr_meets_f2 hksr) (by decide) (by decide))
    (Contract.Meets.mono_room (nat_gcd_limbs_meets_all hkg hka hkd) (by decide) (by decide))
    (nat_pow_limbs_meets_all hkp hka hksq hkm)
    (Contract.Meets.mono_room (nat_make_meets_all hkmk hkn hkf hkb hgv) (by decide) (by decide))
    (Contract.Meets.mono_room (nat_make_placed_meets_all hkmk hkn hkf hkb hgv) (by decide) (by decide))
    (mkNatLit_at hkn hkf 72 (by decide))

theorem nat_binop_meets_placed {k kbg kv ka ks ksq km kd kan kor kx kc ksl ksr kg kp kmk kn kf kb : Nat}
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
    (hgv : ConLecheX86.F2.Prove.Store.GenVar.genVarC.Meets 0 (Kraken.Labels.label! "st_gen_var")) :
    ConLecheX86.F2.Prove.Nat.Node.binopC.Meets 136 (Kraken.Labels.label! "nat_binop") :=
  nat_binop_meets_mk hk hkn hkf 120 (by decide)
    (nat_big_meets_placed hkbg hkv hka hks hksq hkm hkd hkan hkor hkx hkc hksl hksr hkg hkp hkmk hkn hkf hkb hgv)

end ConLecheX86.F2.Prove.Nat.Top
