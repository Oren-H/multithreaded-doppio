import ConLecheX86.Prove.F11.Iota.PartsOfCuts
import ConLecheX86.Prove.F11.Iota.PartsOfNone
import ConLecheX86.Prove.F11.Iota.PartsOfMem
import ConLecheX86.Prove.F11.Iota.PartsOfSegList

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ConLecheX86.Prove.F11.Iota.PO198

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.PartsOf
open ConLecheX86.Prove.F11.G0 (cells32)

variable [XHost] (T : TierI)

/-- A W_IB handle list with its pad is words whose u32 cells are the handles. -/
theorem list_words (hs : List Handle) (b : BitVec 64) :
    (IbList b (cells32 hs) ∗
        memRegion (b + BitVec.ofNat 64 (4 * hs.length)) (round8 (4 * hs.length) - 4 * hs.length)) ⊢
      ∃∗ ws : List (BitVec 64), ⌜ws.length = round8 (4 * hs.length) / 8 ∧
        ∀ i (hi : i < hs.length), segU32 ws i = (BitVec.ofNat 32 hs[i]).toNat⌝ ∗ (b ↦₆₄* ws) := by
  have h := cells_words (cells32 hs) b
  simpa only [cells32, List.length_map, List.getElem_map] using h

end ConLecheX86.Prove.F11.Iota.PO198
