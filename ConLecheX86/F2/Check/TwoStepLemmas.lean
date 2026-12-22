module

public import ConLecheX86.Check.StatementTwoStep
public import ConLecheX86.Isa.StepOutside

@[expose] public section

namespace ConLecheX86.Check.V2.TwoStepLemmas

open Kraken (Labels WellFormedLayout Layout)
open ConLecheX86.Check ConLecheX86.Check.V2 ConLecheX86.Check.V2.FirstReturn
open X86WP.Heap

section Placed

variable [Host]

/-! ## 1. The first-return form from the "eventually" form, at the same `P` -/

theorem foldStep_at_outside {code ro : Program} {k0 k1 : Nat} {a : CallArgs} {t : MachineData}
    {s : MachineState} (hout : ¬ InText code k0 s.pc) {post : MachineState → Prop}
    (h : foldStep code ro k0 k1 a t s post) : post s :=
  step1P_at_outside hout h

theorem firstReach_of_eventually_fold {code ro : Program} {k0 k1 : Nat} {a : CallArgs} {t : MachineData}
    {ra : Int64} {P : MachineState → Prop} (hP : ∀ s, P s → BackAt ra t s) (hout : ReturnOutside code k0 ra)
    {s : MachineState} (h : Eventually (foldStep code ro k0 k1 a t) P s) :
    FirstReach (foldStep code ro k0 k1 a t) (BackAt ra t) P s := by
  induction h with
  | done s hp => exact .done s (hP s hp) hp
  | step s mid hstep _ ih =>
    by_cases hpc : s.pc = ra
    · exact ih s (foldStep_at_outside (hpc ▸ hout) hstep)
    · exact .step s mid (fun hb => hpc hb.1) hstep ih

/-- A parsed return is back at the return address. -/
theorem returnedParse_backAt {P : CallArgs → List (BitVec 8) → Prop} {code ro : Program} {k0 k1 : Nat}
    {a : CallArgs} {R : SepProp} {ra : Int64} {t : MachineData} (s : MachineState)
    (hs : ReturnedParse P code ro k0 k1 a R ra t s) : BackAt ra t s := by
  obtain ⟨hpc, ⟨_, _, hRet, _⟩, _⟩ := hs
  exact ⟨hpc, hRet.1⟩

/-- A return of the second call is back at the return address. -/
theorem returnedFold_backAt {Claim : CallArgs → BitVec 64 → Prop} {code ro : Program} {k0 k1 : Nat}
    {a : CallArgs} {R : SepProp} {ra : Int64} {t : MachineData} (s : MachineState)
    (hs : ReturnedFold Claim code ro k0 k1 a R ra t s) : BackAt ra t s :=
  ⟨hs.1, hs.2.1.1⟩

/-! ## 2. `P` cannot be empty without step one saying that `cl_parse` never answers PARSED -/

end Placed

/-! ## 3. The two forms of B are equivalent -/

end ConLecheX86.Check.V2.TwoStepLemmas
