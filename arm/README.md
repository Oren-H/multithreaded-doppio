# Doppio on AArch64

A translator from the checker's x86-64 assembly to AArch64 assembly, written in Lean, and a proof that it keeps the
meaning of a program.

**`arm/bin/doppio-arm` is not verified.** There is a theorem about the bytes of an AArch64 program file, in the instruction
semantics of [Kraken](https://github.com/AeneasVerif/kraken), but some of what it asks for has only been computed by a
compiled program and not checked by Lean's kernel, and the theorem has not been joined with the release's proof on any
machine. "What is missing" lists this. A `verdict 0` of `doppio-arm` does not carry Doppio's guarantee.

```bash
bash arm/build.sh                 # translate, assemble, link, check the bytes: arm/bin/doppio-arm (not tracked by git), 45 seconds
python3 arm/decode_test.py        # compare the decoder with the GNU assembler, 2 million words, 15 seconds
bash arm/check_text.sh            # compare the text it reads with the text of the release's theorem, 4 minutes
python3 arm/test.py FOLDER        # compare with checker/bin/doppio, under qemu-aarch64; on ARM give --emu ''
(cd arm && lake build X86Arm)     # the proof
(cd arm/release && lake build X86ArmRelease.Witness X86ArmRelease.File)  # the same with con-leche's meaning of ACCEPT, 2 minutes
(cd arm/release && lake build X86ArmRelease.Headline)  # and with con-leche's models, 5 minutes
(cd arm/release && lake build)    # with the release's own proof: builds all of it, tens of gigabytes of memory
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

`build.sh` computes 2 to 4 on the binary that it has made, with these same functions, compiled. All of them hold. So the
printer of the assembly text, the assembler and the linker need no trust any more. The definitions to read for the statement
are `X86Arm/Bytes/Decode.lean` (what the four bytes of an instruction mean; it is trusted, and nothing proves it) and
`X86Arm/Bytes/Process.lean` (`fetch`, `step`, `Exits`, `Started`).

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
without an "if" (`arm_own`, `process_own`, `soundness_own`). **That file has never been compiled**; see below.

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

## What is missing

1. **A build of the joined theorem.** `soundness_own` in `release/X86ArmRelease/Final.lean` needs the whole proof of the
   release to be built first, which takes more memory than the machine had where this was written. What was checked there:
   `soundness_of`, with con-leche's real definitions. `soundness_own` is one application of it.
2. **The computations in Lean's kernel.** That `translateWhole` makes `q` of the release's text, and that `check` answers
   `true` for `q` and the bytes of `bin/doppio-arm`, has been computed by a compiled program (`x86arm --check`). To make a theorem of it, Lean's
   kernel has to compute it, on 627 thousand directives and 4.9 MB of bytes. The release does this for x86-64 in 66
   generated files; `check` is not yet written in a form that the kernel can run fast. Until then this trusts Lean's
   compiler and the reading of the files: `Main.lean` reads the checker's text from `checker/asm`, and `check_text.sh` compares it
   with what the release's own reader makes of the same files, the same directives, one by one.
3. **The machine.** That a processor does what Kraken's AArch64 semantics says, and reads the bytes as the decoder does, is
   an assumption, as it is for x86-64. It covers one thread and memory that nobody else writes.

## What is tested

The 238 files of the Lean Kernel Arena give the same exit status and output as `checker/bin/doppio`, under
`qemu-aarch64`. Not tested: a real ARM machine, large exports, speed, a kernel with pages of 16 or 64 KB (the theorem
takes pages of 4 KB for granted).

`decode_test.py` compares the decoder with the GNU assembler: 2 million words, of every pattern of the upper 11 bits. The
decoder reads 282 thousand of them as an instruction, and the assembler makes the same word of each. The check of the bytes was tested on
38 binaries with one changed bit, at random places in the four parts (`x86arm --check-changed`), and on one with a
changed entry address: it refused all of them.
