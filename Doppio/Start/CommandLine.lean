module

public import Doppio.Start.Os

/-!
# The command line

DEFINITIONS ONLY. The kernel enters the start code with the command line on the stack, and the start code reads it
as its usage line says: `doppio FILE [--work-gib N]`. This module says where the kernel leaves the command line and
which of its arguments is FILE. The theorem of `Doppio/Start/Whole.lean` is stated with both: the kernel's entry state
(`StartState`, `Doppio/Start/Args.lean`) holds the command line as `ArgsAt` says, and with the exit status 0 the name of
the process's input is the `fileArg` of the command line.

* `ArgsAt m sp args`: the command line `args`, the program's name first, in the memory `m` at the kernel's entry
  stack pointer `sp`: the number of arguments at `sp`, then the address of each argument; an argument is a name in
  memory (`CStr`, `Doppio/Start/Os.lean`). Two facts that hold on Linux are taken besides: no argument's address is
  0, and no byte of an argument is one of the 8 bytes below `sp`. The start code needs both: it keeps the address of
  FILE in a register that holds 0 while no FILE was seen, and its calls store their return addresses in those 8 bytes.
* `workGib`, `fileArg`: the FILE of the arguments after the program's name: the first that does not begin with
  `-`, where `--work-gib` takes the argument after it as its number. `fileArg` is defined for every list of
  arguments, also for one that the start code refuses (an option it does not know, a second FILE, a number that
  is no number): such a process exits with 125, and the theorem speaks of the FILE only with the exit status 0.
-/

@[expose] public section

namespace ConLecheX86.Start

/-- **The command line at the kernel's entry**: at `sp` the number of arguments, then the address of each
argument's bytes. No argument's address is 0, and no byte of an argument (its zero byte counted) is one of the 8
bytes below `sp`. -/
def ArgsAt (m : DataMem) (sp : BitVec 64) (args : List (List UInt8)) : Prop :=
  sp.toNat + 8 * (args.length + 2) ≤ 2 ^ 64 ∧
  HasAt m sp (Int.toBytes 8 args.length) ∧
  ∀ (i : Nat) (h : i < args.length), ∃ p : BitVec 64,
    HasAt m (sp + BitVec.ofNat 64 (8 + 8 * i)) (Int.toBytes 8 p.toInt) ∧ CStr m p args[i] ∧ p ≠ 0#64 ∧
    ∀ x : BitVec 64, (x - p).toNat ≤ args[i].length → ¬ (x - (sp - 8#64)).toNat < 8

/-- `--work-gib` -/
def workGib : List UInt8 := [45, 45, 119, 111, 114, 107, 45, 103, 105, 98]

/-- **The FILE of the arguments after the program's name**: the first that does not begin with `-` (byte 45),
where `--work-gib` takes the argument after it as its number. -/
def fileArg : List (List UInt8) → Option (List UInt8)
  | [] => none
  | a :: as =>
    if a.head? = some 45 then
      if a = workGib then
        match as with
        | [] => none
        | _ :: as => fileArg as
      else fileArg as
    else some a

end ConLecheX86.Start
