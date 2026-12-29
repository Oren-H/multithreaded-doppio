# Doppio on AArch64

A translator from the checker's x86-64 assembly to AArch64 assembly, written in Lean, and a proof that it keeps the
meaning of a program.

**`arm/bin/doppio-arm` is verified**, in the sense in which the release's binary is: `doppio_arm_sound`
(`release/X86ArmTheorem/Final.lean`) is a theorem about the bytes of this file, without a premise about the checker, and
Lean has checked it together with the whole proof of the release. It says that every run of the file comes to its end, and
exits with 0 only for an input that con-leche accepts. It speaks of the AArch64 semantics of
[Kraken](https://github.com/AeneasVerif/kraken), of a decoder and of a contract of Linux that are written here and that
nobody else has reviewed; "What is taken for granted" lists them. It holds for the file with the SHA-256
`105c20dc77386869042ccac8e9c55ed018a51e3e53a44c1ffd850c4ea1b1eea8`, which `build.sh` made here, and for no other;
for another file, `kernel.sh` has to be run again.

```bash
bash arm/build.sh                 # translate, assemble, link, check the bytes: arm/bin/doppio-arm (not tracked by git), 45 seconds
python3 arm/decode_test.py        # compare the decoder with the GNU assembler, 2 million words, 15 seconds
bash arm/check_text.sh            # compare the text it reads with the text of the release's theorem, 4 minutes
python3 arm/test.py FOLDER        # compare with checker/bin/doppio, under qemu-aarch64; on ARM give --emu ''
(cd arm && lake build X86Arm)     # the proof
bash arm/kernel.sh                # let Lean's kernel check the bytes of the binary, after build.sh: 10 minutes, 16 GB
python3 arm/kernel/test.py        # these checks refuse a binary with a changed bit, 20 seconds
(cd arm/release && lake build X86ArmRelease.Witness X86ArmRelease.File)  # the same with con-leche's meaning of ACCEPT, 2 minutes
(cd arm/release && lake build X86ArmRelease.Headline)  # and with con-leche's models, 5 minutes
bash arm/kernel.sh --theorem      # the theorem about the binary, with one premise (in arm/release), 15 minutes
bash arm/kernel.sh --release      # and without it: builds the release's whole proof first, hours; see "The whole build"
```

This needs Lean and, on another machine than an ARM one, `binutils-aarch64-linux-gnu` and `qemu-user`. The folder is a
Lake project of its own; nothing of the release depends on it, and it changes nothing in the release.

## How the translation works

- `X86Arm/Translate.lean` has `translate`. Each x86-64 directive becomes a block of AArch64 directives. x86-64's
  registers are `x0` to `x15`, `rsp` is `x4` and not `sp`; `x16`, `x17`, `x19`, `x20`, `x21` are scratch.
- **Flags.** The program comes with an annotation: the flags that are still needed (live) before each directive.
  `translate` checks the annotation and computes only what is live. After a subtraction AArch64's
  carry is the opposite of x86-64's. That form is kept everywhere, so after an addition a live carry is inverted.
- **Calls** push the return address to the stack at `x4`, as x86-64 does, and `ret` takes it from there.
- What `translate` does not know, it refuses. It accepts the whole checker: 449 files, taken as one program.
- `translateWhole` (`X86Arm/Process.lean`) makes ONE program: the release's start code, the six system calls, the checker.
  Only the system calls and the first two instructions are written for AArch64 (`X86Arm/Routine.lean`). In the x86-64
  program that is translated, a block of zero bytes of the same length stands in the place of each.
- `Main.lean` reads assembly text, finds the live flags, runs `translateWhole` and prints the result. `start/link.ld`
  places it. The parts have to lie within 128 MB of each other: with the release's linker script they do not, and the
  linker then puts in jump code of its own, of which no theorem speaks. `build.sh` checks that there is none, and then
  that the binary holds the program (see "The bytes" below).

## What is proved

Lean checks these with the axioms `propext`, `Quot.sound` and `Classical.choice`, without `sorry`.

| Theorem | File | Says |
|---|---|---|
| `M.sound` | `MicroSound.lean` | what each emitted instruction does, from Kraken's AArch64 semantics |
| `trOp_sim` | `Op.lean` | the code for each x86-64 operation other than jumps, calls and returns does what the operation does |
| `translate_sound` | `Program.lean` | the main theorem, about whole programs |
| `translate_returns` | `Program.lean` | the same for a call that returns |
| `twoStep_arm`, `translateText_twoStep` | `Joined.lean`, `Checker.lean` | what is proved about the two calls of an x86-64 text holds of its translation |
| `arm_of` | `release/X86ArmRelease/Statement.lean` | the same where ACCEPT means that con-leche's checking function accepts the input |
| `process_arm` | `Joint.lean` | what every run of the x86-64 process comes to, every run of the AArch64 process comes to |
| `process_of` | `release/X86ArmRelease/Process.lean` | **the statement about the whole process**, if the release's statement about the two calls holds |
| `entry_exists` | `release/X86ArmRelease/Witness.lean` | the state that `process_of` starts from exists, for every command line |
| `check_sound` | `Bytes/Check.lean` | when the function `check` answers `true` for a file and a program, the file holds the program |
| `Holds.run` | `Bytes/Place.lean` | what every run of the program comes to, every run of the bytes of such a file comes to |
| `soundness_of` | `release/X86ArmRelease/Headline.lean` | **the statement about a program file**, if the release's statement holds and the check answers `true` |
| `whole` | `Kernel/Laid.lean` | parts of the program that lie one after the other in the file give `translateWhole … = some q` and `Holds` for the whole |
| `Laid.of_code`, `Laid.of_data` | `Kernel/Fast.lean` | when the kernel's check of a part answers `true`, that part of the text, translated, is what the file holds there |
| `Binary.holds`, `Binary.file_sha256` | `kernel/X86ArmBinary/` (written by `kernel.sh`) | **`doppio-arm` holds what `translateWhole` makes of the release's text**, and its SHA-256 |
| `doppio_arm_of` | `release/X86ArmTheorem/Binary.lean` | the statement about `doppio-arm`, if the release's statement about the two calls holds |
| `doppio_arm_sound` | `release/X86ArmTheorem/Final.lean` | **the statement about `doppio-arm`** |

**The whole process** is `process_of`. Let the release's statement about the two calls hold of a checker's text, and let
`translateWhole` make `q` of the release's start code and that text. Let Linux start `q` with any command line, `q`
lying anywhere in memory, with four bytes for each instruction. Then every run comes to its `exit`, with a status that
is 0, 1, 2, 3 or 125, and it is 0 only if the file that the command line names was opened and read to its end, and
con-leche's checking function accepts the bytes that `read` handed over. "Every run" covers every answer of the
operating system that the release's contract allows. The definitions to read are `ArmProcess` and, in
`X86Arm/System.lean`, `procStep` (a system call at an `svc`, Kraken's step everywhere else), `Entry` and `AtExit`.

**The bytes** are in `X86Arm/Bytes/`. `soundness_of` ends in `ArmSoundness f digest`, which is the release's
`Doppio.Soundness` with an AArch64 process: the file `f` has the SHA-256 `digest`; Linux can start it with every command
line; and every run comes to its exit, with the status 0 only if con-leche accepts the bytes that were read, which then
have a model in every set theory. The process is that of the FILE: an instruction is what the decoder reads from the four
bytes at the program counter, in a segment that the file's own headers call executable. It asks for

1. the release's statement about the two calls of its text (the release proves it);
2. `translateWhole … = some q`: what the translator makes of the start code and that text;
3. `check f q m = true`: the file holds `q`. The function goes through the program and the bytes side by side: each
   instruction, with its labels as distances, must be what the decoder reads there; each data directive must have its
   bytes there; `m`, where the labels are, is a hint that is checked;
4. `inOrder`, `f.sha256 = digest`: computations on the headers and the bytes.

`build.sh` computes 2 to 4 on the binary that it has made, with these same functions, compiled. `kernel.sh` has Lean's
kernel compute them, in another form (next paragraph). All of them hold. So the printer of the assembly text, the
assembler, the linker and Lean's compiler need no trust. The definitions to read for the statement are
`X86Arm/Bytes/Decode.lean` (what the four bytes of an instruction mean; it is trusted, and nothing proves it) and
`X86Arm/Bytes/Process.lean` (`fetch`, `step`, `Exits`, `Started`).

**The kernel's check** is in `X86Arm/Kernel/`. The kernel cannot compute `translateWhole` and `check` of 627 thousand
directives in one go. So the text is cut into the lists that the release's reader declares, at most 256 directives each,
2761 in all. For each there is one theorem: this list, translated with these live flags, is what the file holds from
this address to that one. The bytes of a part are one large number, as in the release's own check
(`Doppio/Bytes/Fast.lean`), and the labels are a search tree. `whole` puts the parts together. `x86arm --kernel` writes
the theorems and `kernel/bytes.py` the bytes of the binary; neither is trusted, as a wrong line gives a theorem that
Lean refuses. The files are not tracked by git, because the binary is not. The release reads its largest table in one
module, which takes more than 10 GB of memory; `kernel/CheckerText/` declares the same lists under the same names in
eight parts, with the release's own functions.

What `System.lean` takes for granted about Linux on AArch64: the contract that the release has for x86-64
(`Doppio/Start/Os.lean`), with the same constants and pages of 4 KB; the numbers of the calls; the arguments in `x0` to
`x5` and the number in `x8`; the answer in `x0`, and every other register kept.

**The link to the release's statement about the two calls** is `translateText_twoStep`. The release proves a statement about the two calls of its
x86-64 text (`Strong.TwoStepStatementWith`, `ConLecheStatement/TwoCalls.lean`): called with the input and an empty work
region, they come back on every path, without a fault, touch only the memory they may, and an ACCEPT of `cl_fold` means
that con-leche's checking function accepts the input. `TwoStep` in `X86Arm/Statement.lean` says the same of an AArch64
program, at every place in memory, with four bytes for each instruction. The theorem: if the release's statement holds of
a text, and `translateText` turns that text into `q`, then `TwoStep` holds of `q`, with the same meaning of ACCEPT.
(`translateText` makes the checker alone, without the start code. `process_of` does not go through `TwoStep`: it carries
over the release's theorem about its whole process.)

The two definitions to read are `TwoStep` and, for what a caller has to see to, `CallOk`: the caller's registers are
those that `view` names, and the return address and the writable memory lie outside the program.

`release/X86ArmRelease/Final.lean` puts the release's proof into `arm_of` and `process_of`, which gives the results
without an "if" (`arm_own`, `process_own`, `soundness_own`).

`translate_returns`, in words. Let `translate` turn `p` into `q`, and let `q` lie anywhere in memory, with four bytes
for each instruction. Then there are two placements of `p` in memory such that: if the x86-64 program, called at a label
without live flags in either placement, gets back to the return address with `Q` of its registers and memory, on
every path, without a fault, and touching only the memory in `Rd` and `Wr`, then the AArch64 program, called with the
same registers and memory, gets back to the return address with `Q` as well, on every path, without a fault,
touching only `Rd` and `Wr`, and running nothing but its own instructions.

**Why two placements?** An x86-64 program can compute with addresses, and jump to any address by a `ret`. At a place
where a flag is live, the AArch64 code may only be entered by the jumps that `translate` has seen. So such a place gets
an address in the x86-64 placement that means nothing on AArch64, moved by one byte in one placement and by two in the
other. A computed jump to it goes wrong in one of the two, and then that run shows what is to be proved. This costs
nothing here: Doppio's theorem holds for every placement.

## The whole build

`kernel.sh --release` builds the release's proof (about 10,000 files), checks the parts of the binary once more with the
release's own module of the text, and then builds `doppio_arm_sound`. So no comparison of texts by a program is part of
the result; `check_text.sh` is about the smaller build with `kernel/CheckerText/`.

It was done once, on 2026-12-29, on a machine with 4 processors and 16 GB of memory, in about 7 hours, failed attempts
included. The release's proof was built first, by `lake build ConLecheX86.Check.FinalTwoStepOwn` in `arm/release`, and in
several runs: Lake goes on where it stopped. It took 32 GB of swap, of which 20 GB were used, and about 17 GB of disk.
Three files need more memory than such a machine has: `ConLecheX86Text/PinData_7dff9c53.lean` (more than 20 GB) and
`ClosedUses.lean` (20 GB) and `ClosedNames.lean` (10 GB) in `ConLecheX86/F2/Compose/`. Let each of them run alone.

Not done for this theorem: what the release's `check.sh` does after the build, the export of the proof and its check by
con-leche and by Doppio. So far only Lean's own kernel has checked it.

## What is taken for granted

1. **The machine.** That a processor does what Kraken's AArch64 semantics says, as for x86-64. It covers one thread and
   memory that nobody else writes.
2. **The decoder**, `X86Arm/Bytes/Decode.lean`: that four bytes mean the instruction that it reads. It is tested against
   the GNU assembler (below).
3. **Linux on AArch64**, `X86Arm/System.lean` and `X86Arm/Bytes/Process.lean`: how it starts a file and what its six calls
   do.
4. **Lean's kernel**, the three axioms, and con-leche's definitions, as for the release.

## What is tested

The 238 files of the Lean Kernel Arena give the same exit status and output as `checker/bin/doppio`, under
`qemu-aarch64`. Not tested: a real ARM machine, large exports, speed, a kernel with pages of 16 or 64 KB (the theorem
takes pages of 4 KB for granted).

`decode_test.py` compares the decoder with the GNU assembler: 2 million words, of every pattern of the upper 11 bits.
The decoder reads 282 thousand of them as an instruction, and the assembler makes the same word of each. The check of
the bytes was tested on 38 binaries with one changed bit, at random places in the four parts (`x86arm --check-changed`),
and on one with a changed entry address: it refused all of them. The kernel's checks were tested in the same way on 36
binaries (`kernel/test.py`): the kernel computed `false` for the changed part each time, and `true` for the part as it
is.