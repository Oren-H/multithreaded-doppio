import ConLecheX86.Prove.F11.RecK
import ConLecheX86Text.F11G4_1

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.F11.RecK

open ConLecheX86.Prove.F11 ConLecheX86.Model ConLecheX86.Model.Ind

/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F11G4_1.fn.ib_rec_k_expected := by rfl

end ConLecheX86.Prove.F11.RecK

namespace ConLecheX86.Prove.F11.RecK

variable [XHost]

/-- **`ib_block_nested_bit` meets `nbC`**, at its place in the reader's reading of the pinned file. -/
theorem ib_block_nested_bit_meets {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F11G4_1.fn.ib_rec_k_expected k) :
    nbC.Meets 0 (Kraken.Labels.label! "ib_block_nested_bit") :=
  nb_meets_code (XInfixAt.append_right (a := rkCode) (code_split ▸ code_eq_text ▸ hk))

end ConLecheX86.Prove.F11.RecK
