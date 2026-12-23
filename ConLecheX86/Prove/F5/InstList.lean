import X86WP.Loop.Tactic
import Kraken.X64.Parser
import AsmRead

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.F5.InstList

/-! ## The code -/

/-- `inst_list` (1 instruction), the text's order, the label alone on a line. -/
def code : Program := ⸨prog|
inst_list:
    jmp inst_rev_range_m⸩

variable [XHost]

/-- **The tail jump** (no stack-size hypothesis): wherever `code` is placed, `inst_list` meets every contract `c`
that `inst_rev_range_m` meets, with the same reservation `d`. -/
theorem tail_meets_any {α : Type} {c : Contract α} {d : Nat} {k : Nat} (hk : XInfixAt code k)
    (hc : c.Meets d (Kraken.Labels.label! "inst_rev_range_m")) :
    c.Meets d (Kraken.Labels.label! "inst_list") := by
  intro x R ra t hcall hargs hacc hstk
  have hl : Kraken.Labels.label! "inst_list" = Host.addrOf k := label_head hk rfl
  refine region_enter (T := c.Outcome d x R ra t) (s := t) (M := fun m => m = t.dmem) (m := t.dmem) hk hl rfl ?_
  unfold code
  apply wpS_label
  apply wpS_jmp
  intro m hm
  subst hm
  exact hc x R ra t hcall hargs hacc hstk

end ConLecheX86.Prove.F5.InstList
