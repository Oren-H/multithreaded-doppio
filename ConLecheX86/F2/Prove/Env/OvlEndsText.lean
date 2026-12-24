import ConLecheX86Text.Version29
import ConLecheX86.F2.Prove.Env.OvlEnds
import ConLecheX86.F2.Prove.Kept.X2EndsText

open Kraken.X64

open X86WP X86WP.Mech

namespace ConLecheX86.F2.Prove.Env.Ends

variable [XHost]

theorem push_end_placed {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.x2_ends k) : ∃ j, XInfixAt codePush j := by
  rw [ConLecheX86.F2.Prove.Kept.X2Ends.ends_eq_text] at hk
  exact ⟨_, hk.append_left.append_right⟩

theorem pop_end_placed {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.x2_ends k) : ∃ j, XInfixAt codePop j := by
  rw [ConLecheX86.F2.Prove.Kept.X2Ends.ends_eq_text] at hk
  exact ⟨_, hk.append_right⟩

theorem push_end_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.x2_ends k) : ovlPushEndC.Meets 0 (Kraken.Labels.label! "ovl_push_end") :=
  (push_end_placed hk).elim fun _ h => push_end_meets_code h

theorem pop_end_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.x2_ends k) : ovlPopEndC.Meets 0 (Kraken.Labels.label! "ovl_pop_end") :=
  (pop_end_placed hk).elim fun _ h => pop_end_meets_code h

end ConLecheX86.F2.Prove.Env.Ends
