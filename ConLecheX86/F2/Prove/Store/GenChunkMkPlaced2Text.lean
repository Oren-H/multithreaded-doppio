import ConLecheX86.F2.Prove.Store.GenChunkMkPlaced2
import ConLecheX86.F2.Prove.Store.GenChunkMk2Text

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.GenChunkMk

variable [XHost]

/-- **`st_mk_bignat` for limbs in their place**, at every placement of the text, given `st_gen_var`'s contract. -/
theorem st_mk_bignat_placed_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bignat k)
    (hgv : ConLecheX86.F2.Prove.Store.GenVar.genVarC.Meets 0 (Kraken.Labels.label! "st_gen_var")) :
    (ConLecheX86.F2.Prove.Store.MkBigNat.mkBigNatGC true).Meets 0 (Kraken.Labels.label! "st_mk_bignat") :=
  BigNat.bignat_placed_meets_code (BigNat.code_eq_text ▸ hk) hgv

end ConLecheX86.F2.Prove.Store.GenChunkMk
