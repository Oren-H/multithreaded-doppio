import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersEntry
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersCopy
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersMem
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersText
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv.ReduceMembers
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.ReduceMembers

open ConLecheX86.F2.Prove.F11.Drv.ReduceMembersCode

section Machine

variable [XHost] (T : TierI)

/-- **The code of `ReduceMembersCode` meets `rmIC T nd`**, at every placement, relative to the callees'
contracts at needs `≤ nd`. -/
theorem rm_meets_code {k : Nat} (hk : XInfixAt code k) (nd na nc nw ns np nq : Nat)
    (hle : na ≤ nd ∧ nc ≤ nd ∧ nw ≤ nd ∧ nq ≤ nd ∧ ns ≤ nd ∧ np ≤ nd) (hpins : PinsLaw T)
    (hal : (ConLecheX86.F2.Prove.F11.G2.allocIC T na).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hpi : (piResultG T np).Meets 0 (Kraken.Labels.label! "ib_pi_result"))
    (hcv : (ccvIC T nc).Meets 0 (Kraken.Labels.label! "check_constant_val"))
    (hwt : (ConLecheX86.F2.Prove.F11.Leaf.whnfTeleK T nw).Meets 0 (Kraken.Labels.label! "ib_whnf_tele"))
    (hms : (ConLecheX86.F2.Prove.F11.Leaf.mkSortK T ns).Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (hct : (ConLecheX86.F2.Prove.F11.Leaf.closeTeleG T nq).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
    (hdq : (defeqC T.V T.K fuelTop).Meets 0 (Kraken.Labels.label! "defeq")) :
    (rmIC T nd).Meets 0 (Kraken.Labels.label! "ib_reduce_members") := by
  intro x R ra t hcall hargs hacc _hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal0, hdf, _⟩ := hcall
  exact (cuts T nd x R ra t).runs_label (fun
      | .entry => r_entry T hk nd na nc nw ns np nq hle hal x R ra t
      | .sh g => r_sh T hk nd na nc nw ns np nq hle hal x R ra t g
      | .cp g => r_cp T hk nd x R ra t g
      | .mem g => r_mem T hk nd na nc nw ns np nq hle hpins hpi hcv hwt hms hct hdq x R ra t g)
    .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal0, hargs, hacc⟩
    (Satisfies.mono (by
      rw [memRegion_zero, emp_sepConj]
      simp only [rmIC, ibC, rmSig]
      xent) hmem)

/-- **`ib_reduce_members` meets `rmIC T nd`.** The code the reader reads from the text of
`ib_reduce_members`, placed anywhere in any host program, meets `rmIC T nd` (M4b's
`reduceMembers mode fe p.nP p.members` at the tier's context `T.I`, in the F11 form `ibC`), whenever the code at
the callees meets their contracts at needs `≤ nd` and the tier's pins obey `PinsLaw T`: the call returns with the
reduced members in the new records (`RMOut`), the argument records untouched, or ends at a give-up. -/
theorem ib_reduce_members_meets {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version26.fn.ib_reduce_members k) (nd na nc nw ns np nq : Nat)
    (hle : na ≤ nd ∧ nc ≤ nd ∧ nw ≤ nd ∧ nq ≤ nd ∧ ns ≤ nd ∧ np ≤ nd) (hpins : PinsLaw T)
    (hal : (ConLecheX86.F2.Prove.F11.G2.allocIC T na).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hpi : (piResultG T np).Meets 0 (Kraken.Labels.label! "ib_pi_result"))
    (hcv : (ccvIC T nc).Meets 0 (Kraken.Labels.label! "check_constant_val"))
    (hwt : (ConLecheX86.F2.Prove.F11.Leaf.whnfTeleK T nw).Meets 0 (Kraken.Labels.label! "ib_whnf_tele"))
    (hms : (ConLecheX86.F2.Prove.F11.Leaf.mkSortK T ns).Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (hct : (ConLecheX86.F2.Prove.F11.Leaf.closeTeleG T nq).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
    (hdq : (defeqC T.V T.K fuelTop).Meets 0 (Kraken.Labels.label! "defeq")) :
    (rmIC T nd).Meets 0 (Kraken.Labels.label! "ib_reduce_members") :=
  rm_meets_code T (code_eq_text ▸ hk) nd na nc nw ns np nq hle hpins hal hpi hcv hwt hms hct hdq

end Machine

end ConLecheX86.F2.Prove.F11.Drv.ReduceMembers
