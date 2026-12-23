module

public import ConLecheX86.Check.Statement2

open Kraken.X64

@[expose] public section

namespace ConLecheX86.Check.V2

open ConLecheX86.Check
open Kraken (Labels WellFormedLayout)
open Kraken.X64.SysV Kraken.X64.Stack
open X86WP.Heap

/-! ## 5. v2's conclusions give v1's -/

/-- `Eventually` under a stronger step. -/
theorem eventually_of_trans {trans trans' : MachineState → (MachineState → Prop) → Prop}
    (ht : ∀ s q, trans s q → trans' s q) {post : MachineState → Prop} {s : MachineState}
    (h : Eventually trans post s) : Eventually trans' post s := by
  induction h with
  | done s hp => exact .done s hp
  | step s mid hs _ ih => exact .step s mid (ht s mid hs) ih

/-- `Eventually` under a weaker post-condition. -/
theorem eventually_post_mono {trans : MachineState → (MachineState → Prop) → Prop} {p q : MachineState → Prop}
    (hpq : ∀ s, p s → q s) {s : MachineState} (h : Eventually trans p s) : Eventually trans q s := by
  induction h with
  | done s hp => exact .done s (hpq s hp)
  | step s mid hs _ ih => exact .step s mid hs ih

/-- `FirstReach` under a weaker post-condition. -/
theorem firstReach_post_mono {trans : MachineState → (MachineState → Prop) → Prop} {stop p q : MachineState → Prop}
    (hpq : ∀ s, p s → q s) {s : MachineState} (h : FirstReach trans stop p s) : FirstReach trans stop q s := by
  induction h with
  | done s hs hp => exact .done s hs (hpq s hp)
  | step s mid hns hs _ ih => exact .step s mid hns hs ih

end ConLecheX86.Check.V2
