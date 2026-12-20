module

public import Leap.Start.Args

/-!
# The whole run, from the kernel's entry

THE THEOREM: `start_ends`. From the kernel's entry state with the command line `args` (`StartState`,
`Leap/Start/Args.lean`) every run of the process ends at `os_exit`; `rdi` holds one of the four answers or 125,
and 0 only if con-leche's pure checker, with its own prelude and pin list and the `And` pin test, accepts the bytes
of the file the process has opened. The process hands `os_openat` no name but the FILE of `args` (`fileArg`,
`Leap/Start/CommandLine.lean`).

The step is what says the last sentence. The runs are those of `sysStep image fs may` (`Leap/Start/Os.lean`)
with `may path` the statement that `path` is the FILE of the arguments after the program's name, and a state at
`os_openat` with another name at `rsi` has no such step. The file system `fs` is any: `fs path b` says that the
file named `path` holds the bytes `b`, and `os_openat` is taken to give an opened file bytes that `fs` gives the
name it was handed (`kernel`). `Ended` is as it was: it speaks of the bytes of the open file and does not name
`fs`.

It joins the reading of the command line (`args_read`, `Leap/Start/Args.lean`: from the kernel's entry state to a
failure or to the directive `_start__parsed` in the state `Parsed`, where `rbx` is 0 or the address of the FILE) to
the run after it (`parsed_ends`, `Leap/Start/Run.lean`). It assumes what `parsed_ends` assumes, with the kernel's
entry state in the place of the state `Parsed`: the checker's text meets its two statements (theorems of the
export), the operating system does what `Leap/Start/Os.lean` says, and the program is the start code followed by
the rest.
-/

@[expose] public section

namespace ConLecheX86.Start

open Kraken (WellFormedLayout Labels)
open ConLecheX86.Text ConLecheX86.Check
open Std Std.ExtHashMap

variable (rest : Program) [L : WellFormedLayout (Start.code ++ rest)] (image : Nat → Prop)
  (fs : List UInt8 → ByteArray → Prop)

/-- **From the kernel's entry state with the command line `args` every run of the process ends at `os_exit`**,
with one of the four answers or 125 in `rdi`, and with 0 only if con-leche's pure checker, with its own prelude and
pin list and the `And` pin test, accepts the bytes of the file the process has opened; and the process hands
`os_openat` no name but the FILE of `args` (the monitor of `sysStep`): IF the checker's text meets its two
statements (proved in the export of `VERIFY.md`) and the operating system does what `Leap/Start/Os.lean` says, with
any file system `fs`. -/
theorem start_ends (E : @OsEntries (host rest)) {code ro : Program} {k0 k1 : Nat}
    (hcode : @Code (host rest) code k0) (hro : @Code (host rest) ro k1)
    (himage : ∀ x : Nat, @V2.CodeSet (host rest) code k0 x → image x)
    (hacc : Strong.AcceptStatementOf code ro) (htwo : Strong.TwoStepStatementOf code ro)
    (h64 : System.Platform.numBits = 64)
    (himg : X86WP.Heap.Heap) (hI : (@textImage (host rest) code ro k0 k1).holds himg)
    (p : Proc) (args : List (List UInt8)) (hs : StartState rest image himg args p) :
    Eventually (@sysStep (host rest) image fs (fun path => fileArg (args.drop 1) = some path))
      (@Ended (host rest)) p := by
  refine eventually_trans _ _ _ _
    (args_read rest image fs (fun path => fileArg (args.drop 1) = some path) E himg args p hs fun _ h => h) ?_
  rintro ⟨⟨d, pc⟩, file⟩ (h | ⟨hpc, hp⟩)
  · exact .done _ h
  · dsimp only at hpc hp
    subst hpc
    exact parsed_ends rest image fs _ E hcode hro himage hacc htwo h64 d file himg hI hp

end ConLecheX86.Start
