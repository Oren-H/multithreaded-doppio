module

public import ConLecheX86.Check.Statement2

open Kraken.X64

@[expose] public section

namespace ConLecheX86.Check.V2.FirstReturn

open Kraken (Labels WellFormedLayout Layout)
open ConLecheX86.Check ConLecheX86.Check.V2

variable [Host]

/-- An execute request that `ExecIn` admits starts at an address of the written `.text`. -/
theorem inText_of_execIn {code : Program} {k0 : Nat} {p : Std.Rco Int64} (h : ExecIn code k0 p) :
    InText code k0 p.lower := by
  obtain ⟨off, len, hle, hlt, hlo, -⟩ := h
  exact ⟨off, by omega, hlo⟩

/-- **A step made in the text**: the step relation `T`, at a program counter inside the written `.text` only. -/
def StepIn [Host] (code : Program) (k0 : Nat) (T : MachineState → (MachineState → Prop) → Prop) (s : MachineState)
    (q : MachineState → Prop) : Prop := InText code k0 s.pc ∧ T s q

theorem eventually_of_stepIn {code : Program} {k0 : Nat} {T : MachineState → (MachineState → Prop) → Prop}
    {P : MachineState → Prop} {s : MachineState} (h : Eventually (StepIn code k0 T) P s) : Eventually T P s := by
  induction h with
  | done s hp => exact .done s hp
  | step s mid hs _ ih => exact .step s mid hs.2 ih

/-- **"Eventually a return" is "the first stop is a return"** for a run whose steps are all made in the text, and a
return address outside it: no step is made at the return address. No condition on the host. -/
theorem firstReach_of_stepIn {code : Program} {k0 : Nat} {T : MachineState → (MachineState → Prop) → Prop}
    {halt P : MachineState → Prop} {ra : Int64} (hP : ∀ s, P s → halt s) (hstop : ∀ s, halt s → s.pc = ra)
    (hout : ReturnOutside code k0 ra) {s : MachineState} (h : Eventually (StepIn code k0 T) P s) :
    FirstReach T halt P s := by
  induction h with
  | done s hp => exact .done s (hP s hp) hp
  | step s mid hs _ ih => exact .step s mid (fun hb => hout (hstop s hb ▸ hs.1)) hs.2 ih

end ConLecheX86.Check.V2.FirstReturn
