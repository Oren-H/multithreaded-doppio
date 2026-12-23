import ConLecheX86.FlushCone.Cap16.TopIndPhase
import ConLecheX86.FlushCone.Cap16.TopValueInv
import ConLecheX86.FlushCone.Cap16.TopListRen

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg u32At)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.Prove.Cap16.TopInd

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top ConLecheX86.Prove.Cap16.EnvFrame

variable [XHost]

/-- **The handles of the counted list at word offset `off`**: the count is half `2 off`, the handles are the
halves after it (`listC`'s cells: the count at `eb + 8 off`, the handles from `eb + 8 off + 4`). -/
def listHs (ews : List (BitVec 64)) (off : Nat) : List (BitVec 32) :=
  (halves ews).extract (2 * off + 1) (2 * off + 1 + u32At ews off 0)

end ConLecheX86.Prove.Cap16.TopInd
