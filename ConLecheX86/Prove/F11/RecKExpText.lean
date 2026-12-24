import ConLecheX86.Prove.F11.RecKExp
import ConLecheX86.Prove.F11.RecKText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace ConLecheX86.Prove.F11.RecK

open ConLecheX86.Prove.F11 ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.Lvl.Zeroness (split8 any_of)
variable [XHost]

/-- **`ib_rec_k_expected` meets its contract** (`rkC V`), at its place in the reader's reading of the pinned file
(it is the file's first function), relative to `ib_flags_at`'s K bit. -/
theorem ib_rec_k_expected_meets {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F11G4_1.fn.ib_rec_k_expected k) (V : ShapeV)
    (hfl : (flagsAtKC V).Meets 0 (Kraken.Labels.label! "ib_flags_at")) :
    (rkC V).Meets 0 (Kraken.Labels.label! "ib_rec_k_expected") :=
  rk_meets_code (XInfixAt.append_left (a := rkCode) (code_split ▸ code_eq_text ▸ hk)) V hfl

end ConLecheX86.Prove.F11.RecK
