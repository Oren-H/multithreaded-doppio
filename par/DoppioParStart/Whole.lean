import DoppioParStart.Calls
import DoppioParStart.Wait

/-!
# The whole parent: from the kernel's entry to `os_exit`

`start_ends`: from the kernel's entry with the command line `args`, every run of the parent comes to `os_exit` with 0 to 3 or 125, and
with 0 only if the process opened the FILE of `args`, read it to its end, and `good` holds of the bytes it read. This holds for every
answer of every system call, for every way of the children to end, and with and without children.

It joins `args_read` (the command line), `parsed_run` (the file and the memory), `ready_run` (`cl_parse`), `workers_started` (the forks),
`wait_run` (the waiting loop) and `fold_run` (the call for the whole list).

What it rests on is in `Assumed`: what the three routines do that the start code calls. Nothing here proves these; and that the bytes of
a file do what `parentStep` and `kidStep` say is not proved here either. Both are the matter of `par/DoppioParLink/`.
-/

open Kraken.X64

namespace Doppio.Par.Fork

open Kraken (WellFormedLayout Labels)
open ConLecheX86.Check ConLecheX86.Start
open Std Std.ExtHashMap

variable (rest : Program) [L : WellFormedLayout (Text.Start.code ++ rest)] (image : Nat → Prop)

/-- **What the theorem about the start code takes from the checker's text**: `Given` (the entries of the system calls, the place of
the text and its tables, and that `rg_cl_fold` answers 0 only if `claim` holds of its range), and

* `parse`: `cl_parse` returns on every path, and leaves `P` when it answers 4;
* `fold`: `cl_fold`, called with `P`, answers 0 only if `good` holds of the input;
* `all`: the claims of ranges that follow each other from 0 to 2^64-1 give `good`, for an input of at most 2^63 bytes. -/
structure Assumed (code ro : Program) (k0 k1 : Nat) (himg : X86WP.Heap.Heap) (P : Strong.CallArgs → List (BitVec 8) → Prop)
    (claim : ByteArray → Nat → Nat → Prop) (good : ByteArray → Prop) : Prop extends Given rest image code ro k0 k1 himg P claim where
  parse : @Strong.ParseStepAt (host rest) (@Strong.ParseConcl P code ro (host rest)) code ro k0 k1
  fold : @Strong.FoldStepAt (host rest) P (@Strong.FoldConcl (fun a c => c = ACCEPT → good a.b) code ro (host rest)) code ro k0 k1
  all : ∀ b, b.size ≤ 2 ^ 63 → AllMean claim good b

variable {code ro : Program} {k0 k1 : Nat} {himg : X86WP.Heap.Heap} {P : Strong.CallArgs → List (BitVec 8) → Prop}
  {claim : ByteArray → Nat → Nat → Prop} {good : ByteArray → Prop}

/-- **From the kernel's entry with the command line `args`, every run of the parent ends at `os_exit`**, with 0 to 3 or 125, and with 0
only if the FILE of `args` was opened and read to its end and `good` holds of its bytes: IF the routines of the checker do what `Assumed`
says. -/
theorem start_ends (A : Assumed rest image code ro k0 k1 himg P claim good) (p : Proc) (args : List (List UInt8))
    (hs : StartState rest image himg args p) :
    Eventually (@parentStep (host rest) image)
      (Stops rest ⟨fun name => fileArgPar (args.drop 1) = some name, good⟩) ⟨p, []⟩ := by
  have E := A.entries
  refine @parent_of_sys (host rest) image _ _ _ _
    (args_read rest image ⟨fun name => fileArgPar (args.drop 1) = some name, good⟩ E himg args p hs fun _ h => h) ?_
  rintro ⟨⟨d, pc⟩, inp⟩ (h | ⟨hpc, hin, hp, hj⟩)
  · exact .done _ h
  dsimp only at hpc hin hp hj
  subst hpc hin
  refine @parent_of_sys (host rest) image _ _ _ _
    (parsed_run rest image _ E himg (goes_done rest image _ himg) d hj hp) ?_
  rintro ⟨⟨d, pc⟩, inp⟩ (h | ⟨hpc, f, hin, hend, hname, hr, hb⟩)
  · exact .done _ h
  dsimp only at hpc hin hr hb
  subst hpc hin
  refine @parent_of_sys (host rest) image _ _ _ _
    (ready_run rest image _ E A.image A.parse himg A.tables d f hb hend hname hr) ?_
  rintro ⟨⟨d, pc⟩, inp⟩ (h | ⟨hpc, f, w, hin, hend, hname, hsh, hP, hj, hsz⟩)
  · exact .done _ h
  dsimp only at hpc hin hsh hP hj hsz
  subst hpc hin
  refine eventually_trans _ _ _ _ (workers_started rest image A.toGiven (some f) hsh hP hj.2) ?_
  rintro ⟨⟨⟨d, pc⟩, inp⟩, kids⟩ ⟨hin, ⟨hpc, hkids, hsh, hP⟩ | ⟨hpc, n, lo, pid, hw⟩⟩
  · dsimp only at hpc hin hsh hP hkids
    subst hpc hin hkids
    exact stops_of_ended rest image _ (fold_run rest image _ E A.image A.fold d f hend hname himg w A.tables hP hsh.toFolding)
  · dsimp only at hpc hin hw
    subst hpc hin
    have hwt := hw.at rest image
    exact wait_run rest image _ E (fun hc => ⟨f, rfl, hend, hname, (A.all f.bytes hsz).use hwt.zero hwt.left hc⟩)
      n 0 d kids (by omega) hwt

#print axioms start_ends

end Doppio.Par.Fork
