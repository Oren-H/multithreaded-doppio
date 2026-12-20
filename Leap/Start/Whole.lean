module

public import Leap.Start.Args

/-!
# The whole run, from the kernel's entry

THE THEOREM: `start_ends`. From the kernel's entry state (`StartState`, `Leap/Start/Args.lean`) every run of the
process ends at `os_exit`; `rdi` holds one of the four answers or 125, and 0 only if con-leche's pure checker, with
its own prelude and pin list and the `And` pin test, accepts the bytes of the file the process has opened.

It joins the reading of the command line (`args_read`, `Leap/Start/Args.lean`: from the kernel's entry state to a
failure or to the directive `_start__parsed` in the state `Parsed`) to the run after it (`parsed_ends`,
`Leap/Start/Run.lean`). It assumes what `parsed_ends` assumes, with the kernel's entry state in the place of the
state `Parsed`: the checker's text meets its two statements (theorems of the export), the operating system does
what `Leap/Start/Os.lean` says, and the program is the start code followed by the rest.
-/

@[expose] public section

namespace ConLecheX86.Start

open Kraken (WellFormedLayout Labels)
open ConLecheX86.Text ConLecheX86.Check
open Std Std.ExtHashMap

variable (rest : Program) [L : WellFormedLayout (Start.code ++ rest)] (image : Nat → Prop)

/-- **From the kernel's entry state every run of the process ends at `os_exit`**, with one of the four answers or
125 in `rdi`, and with 0 only if con-leche's pure checker, with its own prelude and pin list and the `And` pin
test, accepts the bytes of the file the process has opened: IF the checker's text meets its two statements (proved
in the export of `VERIFY.md`) and the operating system does what `Leap/Start/Os.lean` says. -/
theorem start_ends (E : @OsEntries (host rest)) {code ro : Program} {k0 k1 : Nat}
    (hcode : @Code (host rest) code k0) (hro : @Code (host rest) ro k1)
    (himage : ∀ x : Nat, @V2.CodeSet (host rest) code k0 x → image x)
    (hacc : Strong.AcceptStatementOf code ro) (htwo : Strong.TwoStepStatementOf code ro)
    (h64 : System.Platform.numBits = 64)
    (himg : X86WP.Heap.Heap) (hI : (@textImage (host rest) code ro k0 k1).holds himg)
    (p : Proc) (hs : StartState rest image himg p) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest)) p := by
  refine eventually_trans _ _ _ _ (args_read rest image E himg p hs) ?_
  rintro ⟨⟨d, pc⟩, file⟩ (h | ⟨hpc, hp⟩)
  · exact .done _ h
  · dsimp only at hpc hp
    subst hpc
    exact parsed_ends rest image E hcode hro himage hacc htwo h64 d file himg hI hp

end ConLecheX86.Start
