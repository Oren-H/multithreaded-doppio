import ConLecheX86Text.Version9
import ConLecheX86.F2.Prove.Store.GenChunkMk2
import ConLecheX86.F2.Prove.Store.GenChunkMkStr2
import ConLecheX86.F2.Prove.Store.GenVarProof2

open X86WP X86WP.Mech
open ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.GenChunkMk

variable [XHost]

theorem st_mk_bignat_meets_full_f2 {k kv : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.st_mk_bignat k)
    (hkv : XInfixAt ConLecheX86.Text.Version9.fn.st_gen_var kv) :
    ConLecheX86.F2.Prove.Store.MkBigNat.mkBigNatC.Meets 0 (Kraken.Labels.label! "st_mk_bignat") :=
  st_mk_bignat_meets_f2 hk (ConLecheX86.F2.Prove.Store.GenVar.st_gen_var_meets_f2 hkv)

theorem st_intern_str_meets_full_f2 {k kv : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.st_intern_str k)
    (hkv : XInfixAt ConLecheX86.Text.Version9.fn.st_gen_var kv) :
    ConLecheX86.F2.Prove.Store.InternStr.internStrC.Meets 0 (Kraken.Labels.label! "st_intern_str") :=
  st_intern_str_meets_f2 hk (ConLecheX86.F2.Prove.Store.GenVar.st_gen_var_meets_f2 hkv)

end ConLecheX86.F2.Prove.Store.GenChunkMk
