import ConLecheX86Text.Version9
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F7.StepBase2
import ConLecheX86.F2.Prove.F7.StepHead2
import ConLecheX86.F2.Prove.F7.StepHeadB2
import ConLecheX86.F2.Prove.F7.StepUnf2
import ConLecheX86.F2.Prove.F7.StepDisp2

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Step
open_if_ns ConLecheX86.Prove

open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm

section Regions

variable [XHost] (K : EnvV → Nat → Bool → KnotH)

/-- **`lazy_delta_step` meets its contract on the blocks, from the regions of `.entry` and `.ha`**: the fourteen
regions composed, the two of `StepHead2` taken as hypotheses (`hentry`, `hha`, at `V := KView.withEnv W`). -/
theorem lazy_delta_step_meets_code_of (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat}
    (hnu : nu + 112 ≤ cStackSlack) (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K nu n)
    (hentry : ∀ (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64)
      (t : MachineData),
      (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n y R ra t).Region
        ((ConLecheX86.F2.Prove.F7.Arm.stepC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 y R ra t)
        .entry)
    (hha : ∀ (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64)
      (t : MachineData) (sl : List (BitVec 64)) (cur : Nat),
      (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n y R ra t).Region
        ((ConLecheX86.F2.Prove.F7.Arm.stepC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 y R ra t)
        (.ha sl cur)) :
    (ConLecheX86.F2.Prove.F7.Arm.stepC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0
      (Kraken.Labels.label! "lazy_delta_step") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n x R ra t).runs_label (fun
    | .entry => hentry x R ra t
    | .ha sl cur => hha x R ra t sl cur
    | .haDone sl cur => r_haDone K W hk hnu hc x R ra t sl cur
    | .efA sl cur nm us c φc => r_efA K W hk hnu hc x R ra t sl cur nm us c φc
    | .hbS sl ua hintA hA φc => r_hbS K W hk hnu hc x R ra t sl ua hintA hA φc
    | .hb sl ua hintA hA φc cur => r_hb K W hk hnu hc x R ra t sl ua hintA hA φc cur
    | .hbDone sl ua hintA hA φc cur => r_hbDone K W hk hnu hc x R ra t sl ua hintA hA φc cur
    | .efB sl ua hintA hA φc cur nm us c => r_efB K W hk hnu hc x R ra t sl ua hintA hA φc cur nm us c
    | .disp sl ua hintA hA ub hintB hB φc =>
        r_disp (ConLecheX86.F2.Prove.F7.KView.withEnv W) K hk hnu hc (viewFindStable_withEnv W) x R ra t sl ua hintA hA
          ub hintB hB φc
    | .unfA sl σc xc φc => r_unfA (ConLecheX86.F2.Prove.F7.KView.withEnv W) K hk hnu hc x R ra t sl σc xc φc
    | .unfB sl σc xc φc => r_unfB (ConLecheX86.F2.Prove.F7.KView.withEnv W) K hk hnu hc x R ra t sl σc xc φc
    | .same sl σc xc φc =>
        r_same (ConLecheX86.F2.Prove.F7.KView.withEnv W) K hk hnu hc (viewFindStable_withEnv W) x R ra t sl σc xc φc
    | .quick sl σc xc φc p q =>
        r_quick (ConLecheX86.F2.Prove.F7.KView.withEnv W) K hk hnu hc x R ra t sl σc xc φc p q
    | .out sl σc xc φc v => r_out (ConLecheX86.F2.Prove.F7.KView.withEnv W) K hk hnu hc x R ra t sl σc xc φc v)
    .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hal⟩ hmem

/-- **`lazy_delta_step` meets its contract** on the blocks, relative to the callees' contracts, at
`V := KView.withEnv W`: the fourteen regions, `StepHead2`'s `r_entry` and `r_ha` among them. -/
theorem lazy_delta_step_meets_code (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat}
    (hnu : nu + 112 ≤ cStackSlack) (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K nu n) :
    (ConLecheX86.F2.Prove.F7.Arm.stepC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0
      (Kraken.Labels.label! "lazy_delta_step") :=
  lazy_delta_step_meets_code_of K W hk hnu hc
    (fun y R ra t => r_entry (ConLecheX86.F2.Prove.F7.KView.withEnv W) K hk hnu hc y R ra t)
    (fun y R ra t sl cur => r_ha K W hk hnu hc y R ra t sl cur)

/-- **`lazy_delta_step` (the text) meets its contract** `stepC` (models' `lazyDeltaStepFHF2` over
the knot `K fe n e`, the knot form `rmC` at rank `n`), relative to the knot's entries at rank `n` (`whnf_core`
only), `defeq_spine` and `quick_defeq` at rank `n`, `env_find`, and `unfold_whnf_c` (`uwhC`,
the head facts at the call) and `str_of_list_expand` (`strExpK`) off the cycle; at `V := KView.withEnv W` (any `W`). -/
theorem lazy_delta_step_meets (W : KView) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.lazy_delta_step k)
    {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack) (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K nu n) :
    (ConLecheX86.F2.Prove.F7.Arm.stepC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0
      (Kraken.Labels.label! "lazy_delta_step") :=
  lazy_delta_step_meets_code K W (code_eq_text ▸ hk) hnu hc

end Regions

end ConLecheX86.F2.Prove.F7.Step
