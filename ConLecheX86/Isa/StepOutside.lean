module

public import ConLecheX86.Isa.FirstReturnV2

@[expose] public section

namespace ConLecheX86.Check.V2.FirstReturn

open Kraken (Labels WellFormedLayout Layout)
open ConLecheX86.Check ConLecheX86.Check.V2

variable [Host]

theorem step1P_at_outside {Rd Wr : Nat → Prop} {code : Program} {k0 : Nat} {s : MachineState}
    (hout : ¬ InText code k0 s.pc) {post : MachineState → Prop}
    (h : step1P Rd Wr (ExecIn code k0) Host.exe s post) : post s := by
  unfold step1P Executable.step at h
  dsimp only at h
  exact @allP_interp_outside _ Host.exe.labels _ _ code k0 post (fun pc s => .done ⟨s, pc⟩) _ s.data s.pc hout
    (dataSize_at s.pc) h

end ConLecheX86.Check.V2.FirstReturn
