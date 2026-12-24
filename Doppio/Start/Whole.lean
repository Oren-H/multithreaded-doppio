module

public import Doppio.Start.Args
public import Doppio.Start.Calls

open Kraken.X64

/-!
# The whole run, from the kernel's entry

THE THEOREMS: `start_ends_of`, for any meaning of an ACCEPT, and `start_ends`, from the premise `Strong.TwoCalls`. The
program of the process is the start code (`ConLecheX86.Text.Start.code`, as
`Doppio/Start/Text.lean` reads `checker/start/_start.s`) followed by any rest; the checker's text sits anywhere in it and
meets the premise `Strong.TwoCalls`; the operating system does what the contract says (`kernel`, `Doppio/Start/Os.lean`).
Then from the kernel's entry state with the command line `args` (`StartState`, `Doppio/Start/Args.lean`) every run of the
process (`sysStep`) ends at `os_exit` (`Ended`): `rdi` holds one of the four answers or 125, and when it holds 0,

* the process has opened a file under the name that is the FILE of `args` (`fileArg`, `Doppio/Start/CommandLine.lean`);
* it has read that file until `read` answered 0;
* con-leche's parser reads the bytes that `read` handed over, and con-leche's plain checking function accepts them
  (`PureAccepts`).

"Every run" covers every answer that the contract admits, at every call: every failure, every way in which `read` cuts
the input into pieces, every address of new memory.

It joins the reading of the command line (`args_read`, `Doppio/Start/Args.lean`: from the kernel's entry state to a failure
or to the directive `_start__parsed` in the state `Parsed`), the opening and the reading of the input (`parsed_run`,
`Doppio/Start/Setup.lean`: from there to the state `Ready`) and the two calls (`ready_run`, `Doppio/Start/Calls.lean`).
-/

public section

namespace ConLecheX86.Start

open Kraken (WellFormedLayout Labels)
open ConLecheX86.Text ConLecheX86.Check

variable (rest : Program) [L : WellFormedLayout (Start.code ++ rest)] (image : Nat → Prop)

/-- **From the kernel's entry state with the command line `args` every run of the process ends at `os_exit`**, with one
of the four answers or 125 in `rdi`, and with 0 only if the process opened the FILE of `args`, read it to its end, and
`good` holds of the bytes it read: IF the two calls of the checker's text return and an ACCEPT means `good` of the input
(`Strong.TwoStepG`). -/
theorem start_ends_of {good : ByteArray → Prop} (E : @OsEntries (host rest)) {code ro : Program} {k0 k1 : Nat}
    (hcode : @Code (host rest) code k0) (hro : @Code (host rest) ro k1)
    (himage : ∀ x : Nat, @V2.CodeSet (host rest) code k0 x → image x)
    (htwo : Strong.TwoStepG (fun a c => c = ACCEPT → good a.b) code ro) (h64 : System.Platform.numBits = 64)
    (himg : X86WP.Heap.Heap) (hI : (@textImage (host rest) code ro k0 k1).holds himg)
    (p : Proc) (args : List (List UInt8)) (hs : StartState rest image himg args p) :
    Eventually (@sysStep (host rest) image)
      (@Ended (host rest) ⟨fun name => fileArg (args.drop 1) = some name, good⟩) p := by
  refine eventually_trans _ _ _ _
    (args_read rest image ⟨fun name => fileArg (args.drop 1) = some name, good⟩ E himg args p hs fun _ h => h) ?_
  rintro ⟨⟨d, pc⟩, inp⟩ (h | ⟨hpc, hin, hp⟩)
  · exact .done _ h
  · dsimp only at hpc hin hp
    subst hpc hin
    exact parsed_run rest image _ E himg
      (ready_run rest image _ E hcode hro himage htwo h64 himg hI) d hp

/-- **The same from the premise `TwoCalls`**: with 0 only if con-leche's plain checking function accepts the bytes. -/
theorem start_ends (E : @OsEntries (host rest)) {code ro : Program} {k0 k1 : Nat}
    (hcode : @Code (host rest) code k0) (hro : @Code (host rest) ro k1)
    (himage : ∀ x : Nat, @V2.CodeSet (host rest) code k0 x → image x)
    (htwo : Strong.TwoCalls code ro) (h64 : System.Platform.numBits = 64)
    (himg : X86WP.Heap.Heap) (hI : (@textImage (host rest) code ro k0 k1).holds himg)
    (p : Proc) (args : List (List UInt8)) (hs : StartState rest image himg args p) :
    Eventually (@sysStep (host rest) image)
      (@Ended (host rest) ⟨fun name => fileArg (args.drop 1) = some name, PureAccepts⟩) p :=
  start_ends_of rest image E hcode hro himage htwo.calls h64 himg hI p args hs

end ConLecheX86.Start
