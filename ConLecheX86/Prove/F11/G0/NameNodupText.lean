import ConLecheX86.Prove.F11.G0.NameNodup
import ConLecheX86.Prove.F11.G0.CodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F9

namespace ConLecheX86.Prove.F11.G0.NameNodup

open ConLecheX86.Prove.F11.G0 (NArgs nameNodupC StackMem)
open ConLecheX86.Prove.F11.G0.NameNodupCode (b0 b1 b2 b3 code code_eq_text)
open ConLecheX86.Prove.Lvl.Zeroness (split8 any_of)
variable [XHost]

/-- **`ib_name_nodup` meets `nameNodupC`**: the code the reader reads from the pinned text, placed anywhere in any host program, relative to `lps_has` meeting `lpsHasC`. -/
theorem ib_name_nodup_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F11G0_1.fn.ib_name_nodup k)
    (hlh : LpsHas.lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has")) :
    nameNodupC.Meets 0 (Kraken.Labels.label! "ib_name_nodup") :=
  nn_meets_code (code_eq_text ▸ hk) hlh

end ConLecheX86.Prove.F11.G0.NameNodup
