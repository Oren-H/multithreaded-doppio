# Doppio on AArch64

A translator from the checker's x86-64 assembly to AArch64 assembly, written in Lean, and a proof that it keeps the
meaning of a program.

**`arm/bin/doppio-arm` is not verified.** The theorems are about the program that the translator makes, start code and
system calls included, in the instruction semantics of [Kraken](https://github.com/AeneasVerif/kraken). What is between
that and the bytes of the ARM binary is listed under "What is missing". A `verdict 0` of `doppio-arm` does not carry
Doppio's guarantee.

```bash
bash arm/build.sh                 # translate, assemble, link: arm/bin/doppio-arm (not tracked by git), 20 seconds
bash arm/check_text.sh            # compare the text it reads with the text of the release's theorem, 4 minutes
python3 arm/test.py FOLDER        # compare with checker/bin/doppio, under qemu-aarch64; on ARM give --emu ''
(cd arm && lake build X86Arm)     # the proof
(cd arm/release && lake build X86ArmRelease.Witness)  # the same with con-leche's meaning of ACCEPT, 2 minutes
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
  linker then puts in jump code of its own, of which no theorem speaks. `build.sh` checks that there is none.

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

**The whole process** is `process_of`. Let the release's statement about the two calls hold of a checker's text, and let
`translateWhole` make `q` of the release's start code and that text. Let Linux start `q` with any command line, `q`
lying anywhere in memory, with four bytes for each instruction. Then every run comes to its `exit`, with a status that
is 0, 1, 2, 3 or 125, and it is 0 only if the file that the command line names was opened and read to its end, and
con-leche's checking function accepts the bytes that `read` handed over. "Every run" covers every answer of the
operating system that the release's contract allows. The definitions to read are `ArmProcess` and, in
`X86Arm/System.lean`, `procStep` (a system call at an `svc`, Kraken's step everywhere else), `Entry` and `AtExit`.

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
without an "if" (`arm_own`, `process_own`). **That file has never been compiled**; see below.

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

1. **A build of the joined theorem.** `process_own` needs the whole proof of the release to be built first, which takes
   more memory than the machine had where this was written. What was checked there: `process_of`, with con-leche's real
   definitions. `process_own` is one application of it.
2. **From the theorem's program to the file.** `process_own` speaks of what `translateWhole` makes of `Text.Start` and
   `Text.Version37`, the texts of the release's theorem. That it makes something of them, and what, comes from running it
   (`build.sh`), not from a proof. `build.sh` takes the start code from the same Lean definition as the theorem;
   `check_text.sh` compares the checker's text that `build.sh` translates with what the release's own reader makes of the
   same files: the same directives, one by one. The printing of the result is trusted.
3. **The bytes.** The release has a theorem about the bytes of `checker/bin/doppio`. Here the assembler and the linker
   are trusted. (`build.sh` compares the read-only data with the release's, and the length of each part before and after
   the linker.)
4. **The machine.** That a processor does what Kraken's AArch64 semantics says is an assumption, as it is for x86-64. It
   covers one thread and memory that nobody else writes.

## What is tested

The 238 files of the Lean Kernel Arena give the same exit status and output as `checker/bin/doppio`, under
`qemu-aarch64`. Not tested: a real ARM machine, large exports, speed, a kernel with pages of 16 or 64 KB (the theorem
takes pages of 4 KB for granted).
