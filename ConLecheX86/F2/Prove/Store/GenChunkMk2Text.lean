import ConLecheX86.F2.Prove.Store.GenChunkMk2
import ConLecheX86Text.Version29

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.GenChunkMk

open_if_ns ConLecheX86.Prove.Store.GenChunkMk ConLecheX86.Prove.Store ConLecheX86.Prove
set_option linter.unusedSectionVars false
variable [XHost]

namespace BigNat

omit [XHost] in
theorem code_eq_text : code = ConLecheX86.Text.Version29.fn.st_mk_bignat := by rfl

end BigNat

theorem st_mk_bignat_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.st_mk_bignat k)
    (hgv : ConLecheX86.F2.Prove.Store.GenVar.genVarC.Meets 0 (Kraken.Labels.label! "st_gen_var")) :
    ConLecheX86.F2.Prove.Store.MkBigNat.mkBigNatC.Meets 0 (Kraken.Labels.label! "st_mk_bignat") :=
  BigNat.bignat_meets_code (BigNat.code_eq_text ▸ hk) hgv

end ConLecheX86.F2.Prove.Store.GenChunkMk
