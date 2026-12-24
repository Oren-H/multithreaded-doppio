import ConLecheX86.F2.Prove.Lvl.ZeronessMeets
import ConLecheX86Text.Version30

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link

namespace ConLecheX86.F2.Prove.Lvl.Zeroness

open ConLecheX86.Prove.Lvl.Zeroness (zclass comb comb_one comb_zero comb_max zclass_le zclass_zero zclass_succ
  zclass_param zclass_imax zclass_max split8 split24 any_of tagNe)

set_option maxRecDepth 1000000 in
/-- The code is the text's `lvl_zeroness`. -/
theorem codeL_eq_text : codeL = ConLecheX86.Text.Version30.fn.lvl_zeroness := by rfl

variable [XHost]

/-- **`lvl_zeroness` meets its contract at the text.** The code the reader reads from the text of `lvl_zeroness`,
placed anywhere in any host program, meets `zC` with no stack reservation: for every store `st` with `WF2` whose arena
units `us` are in memory at `r15` (`ArenaOK2`) and every handle `u` in `edi` that decodes to a level `l`, with the
stack area `[lo, rsp)` handed over and `lo + 32 ≤ lim`, the call returns with the System V registers kept and
`rax = zclass l`, the arena, the limit word and the stack area as they were (any contents in the area); or it ends at
`cl_exhausted` (`GiveUpAt`). -/
theorem lvl_zeroness_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.lvl_zeroness k) :
    zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness") :=
  zC_meets_code (codeL_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Lvl.Zeroness
