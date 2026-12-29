import X86ArmRelease.Process
import X86Arm.Bytes.Check
import Doppio.Headline.Witness

/-!
# What the exit status 0 of a process of the AArch64 FILE means

`Process.lean` is about the program that the translator makes, a list of instructions with labels, at any placement. Here
it is about the bytes of a program file.

* `file_of`: when the check (`X86Arm/Bytes/Check.lean`) answers `true` for the file and that program, then every run of the
  file's process ends with an exit status, and with 0 only if the file that the command line names was read to its end and
  con-leche's checking function accepts its bytes.
* `started_exists`: for every command line there is a state in which Linux starts the process.
-/

namespace X86Arm.Release

open Doppio (File)
open ConLecheX86.Start ConLecheX86.Check ConLecheX86.Check.Strong
open X86Arm.Bytes (Started Exits)

/-- **The statement about the AArch64 program file `f`.** `Started`, `step` and `Exits` are in `X86Arm/Bytes/Process.lean`. -/
def FileProcess (f : File) : Prop :=
  ∀ (args : List (List UInt8)) (p : X86Arm.Proc), Started f args p →
    Eventually (Bytes.step f) (fun p => ∃ status, Exits f p status ∧
      (status = 0 → ∃ name fd b, fileArg (args.drop 1) = some name ∧
        p.input = some ⟨name, fd, b, true⟩ ∧ PureAcceptsOwn b)) p

/-- From the program to a file that holds it. -/
theorem file_of_process {q : AProg} (h : ArmProcess q) {f : File} {m} (hc : Bytes.check f q m = true) : FileProcess f := by
  intro args p hs
  obtain ⟨pos, hh⟩ := Bytes.check_sound hc
  letI := hh.wf
  refine eventually_weaken _ _ _ _ ?_ (hh.run (h hh.four args p (hh.started hs)))
  rintro p ⟨h1, h2, h3⟩
  exact ⟨_, hh.exits h1, fun h0 => h3 (by omega)⟩

/-- **The theorem about a file, from its bytes and the two-call statement of the release.** -/
theorem file_of {code ro : XProg} (h : TwoStepStatementOf code ro) (h64 : System.Platform.numBits = 64)
    {live : Nat → Live} {L : LabelLive} {q : AProg}
    (hq : translateWhole live L ConLecheX86.Text.Start.code ConLecheX86.Text.Start.rodata code ro = some q)
    {f : File} {m} (hc : Bytes.check f q m = true) : FileProcess f :=
  file_of_process (process_of h h64 hq) hc

/-- **A state in which Linux starts a process of `f` with the command line `args` exists**, when the file's segments lie one
after the other below `2 ^ 32`. The memory is the one that the release builds for x86-64. -/
theorem started_exists (f : File) (hdis : f.loaded.Pairwise fun g h => g.addr + g.memsz ≤ h.addr)
    (hend : ∀ g ∈ f.loaded, g.addr + g.memsz ≤ 2 ^ 32) (args : List (List UInt8)) (h0 : ∀ a ∈ args, 0 ∉ a)
    (hn : args.length < 2 ^ 32) (hl : (args.map List.length).sum < 2 ^ 32) : ∃ p, Started f args p := by
  obtain ⟨p, h⟩ := Doppio.entry_exists f hdis hend args h0 hn hl
  exact ⟨⟨⟨{ regs := { SP := p.m.data.regs.rsp }, status := ⟨false, false, false, false⟩, dmem := p.m.data.dmem },
    .ofNat f.entry⟩, none⟩, ⟨rfl, h.loaded, h.aligned, h.stack, h.args, rfl⟩⟩

#print axioms file_of
#print axioms started_exists

end X86Arm.Release
