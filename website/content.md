# Doppio and Multithreaded Doppio

Doppio is a program that checks files of Lean proofs. It is written in x86-64 assembly, and it comes with a proof about the bytes of its own program file: when Doppio accepts a file, the theorems in that file do not contradict each other. The proof is written in Lean and checked by Lean. Multithreaded Doppio is a fork that divides the checking among several processes, and its goal is a proof of the same strength. That proof is not finished.

Part 1 of this page follows Doppio from the command line to the answer and then goes through every step of its verification: what is proved, what is only tested and what has to be trusted. Part 2 does the same for Multithreaded Doppio and says what is still missing. The page assumes that you can program and know roughly what a proof assistant is. The Lean, the assembly and the Linux that you need are explained where they come up.

## The example

Lean is a programming language in which a mathematical statement is a type, and a proof of the statement is a value of that type. A Lean file is a list of *declarations*. A declaration gives a name to a definition, to a theorem (a statement with its proof), to an *inductive type* (a type given by the ways to build its values), or to an *axiom* (a statement assumed without proof). A declared name is also called a *constant*. This small Lean file is used on the whole page. It defines its own numbers, so that nothing from Lean's library is needed.

```lean
prelude

inductive N : Type where
  | zero : N
  | succ (n : N) : N

inductive Same {A : Type} (a : A) :
    A → Prop where
  | refl : Same a a

def one : N := N.succ N.zero

def two : N := N.succ one

noncomputable def add (a b : N) : N :=
  N.rec (motive := fun _ => N) a
    (fun _ s => N.succ s) b

theorem add_zero (a : N) :
    Same (add a N.zero) a := Same.refl

theorem one_add_one :
    Same (add one one) two := Same.refl

theorem sum_again :
    Same (add (add one one) N.zero) two :=
  one_add_one
```

In the code on this page, keywords are purple, names from Lean's or another library are teal, numbers and strings are orange, and comments are gray-green. A number in `N` is either `zero` or the successor `succ` of another number. `Same a b` states that `a` and `b` are equal, and `refl` is its only proof: everything is the same as itself. `N.rec` is the recursion that Lean makes for `N`; here it applies `succ` to `a` as many times as `b` says.

Written out for a proof checker, the file is a list of eight declarations. Doppio always puts five built-in declarations of its own in front, so the eight have the positions 5 to 12. The order differs from the source: Lean writes each declaration after the ones that it uses, and otherwise in an order of its own.

| Position | Name | Kind | What it says |
|---|---|---|---|
| 0 to 4 | `Eq`, `Nat`, `Empty`, `False`, `Bool` | inductive types | built in, put in front of every file |
| 5 | `N` | inductive type | the numbers |
| 6 | `Same` | inductive type | equality |
| 7 | `add` | definition | addition |
| 8 | `add_zero` | theorem | a + 0 = a |
| 9 | `one` | definition | 1 |
| 10 | `two` | definition | 2 |
| 11 | `one_add_one` | theorem | 1 + 1 = 2 |
| 12 | `sum_again` | theorem | (1 + 1) + 0 = 2, proved by `one_add_one` |

An altered copy of the file is used to show rejections. In it `one_add_one` claims 1 + 1 = 1, and `sum_again` claims (1 + 1) + 0 = 1. The proofs are unchanged. The answers and addresses on this page come from running the programs of the repository on these two files on December 26, 2026.

## Overview

{{fig:overview}}

{{contents}}

# Part 1: Doppio

## Proof files and proof checkers

Lean can write a theorem, together with everything the theorem rests on, into a text file called an *export*. Each line is a small record that gives a number to a name or to a term, or that makes a declaration out of numbered pieces. A *term* is any expression of Lean's language, so types, statements and proofs are all terms. A term is *well-formed* if its parts fit together, as the arguments of a function fit its parameters. The export of the example has 156 lines. These are the last two:

```json
{"const":{"name":36,"us":[]},"ie":107}
{"thm":{"all":[37],"levelParams":[],
  "name":37,"type":106,"value":107}}
```

(The second line is broken here to fit.) The first line says that term 107 is the constant with the name number 36, which is `one_add_one`. The second line declares a theorem. Its name is number 37, `sum_again`; its statement is term 106; its proof is term 107.

A proof checker goes through the declarations in order. For a theorem it computes the type of the proof and compares it with the statement. If every declaration passes, the checker accepts the file.

An accepted file is only as reliable as the checker. A mistake in the checker can let a false theorem through, so it is worth proving that the checker is right.

## con-leche

*con-leche* is a proof checker written in Lean, with a Lean proof that every file it accepts has a model. A *model* assigns a set to each declared constant. This determines a set for every term, and the term is said to *denote* that set. In a model three things hold: each constant is a member of the set that its type denotes, each definition stands for the same set as its value, and each recursion such as `N.rec` computes by its rules.

In a model, a statement denotes either the empty set or a set with one element. The constant `one_add_one` has to be a member of the set for `Same (add one one) two`, so that set is not empty, and the statement is true in the model. The statement `False` denotes the empty set, which has no members. So no constant of a file with a model can have the type `False`. This is what it means that the file proves no contradiction. The same holds for `Empty`, a type without values.

con-leche's checking function is a loop over the list `ds` of declarations:

```lean
def checkDeclsPure (ops : CheckerOps m)
    (pins : List NatOpPinSet)
    (ds : List Declaration) : m Env :=
  ds.foldlM (checkDecl mode ops pins)
    Env.empty
```

The loop starts with an empty *environment*, the list of constants accepted so far. `checkDecl` checks one declaration against the environment. It returns the environment with the declaration added, or an error, which ends the loop. The other names can be ignored here: `foldlM` is the loop, `ops` holds the basic operations on terms, `pins` holds known definitions of a few operations on numbers, and `m` and `mode` are settings.

con-leche is a Lean program, so it has to be compiled before it runs. Its proof is about the Lean function and does not cover the compiler or the runtime library that is linked into the program. A mistake in either could make the running program accept a file that the proved function rejects.

Doppio closes this gap. Its theorem is about the bytes of an executable file, and it says that Doppio accepts only what con-leche's checking function accepts. Doppio contains no compiled code. AI agents wrote it directly in assembly, about 63,000 instructions, and also wrote the proofs, in part following those of con-leche. A human started and steered the work. Doppio follows con-leche's rules, with data structures and an algorithm of its own.

## A run of Doppio

A program asks Linux for anything outside its own memory through *system calls*. Doppio makes six kinds: `openat` opens a file, `read` reads from it, `mmap` gets memory, `madvise` gives advice about memory or hands it back, `write` prints, and `exit_group` ends the process with a number, the *exit status*. The exit status is Doppio's answer.

{{fig:run}}

The checker proper is two assembly routines. `cl_parse` turns the bytes of the file into tables of terms and a list of declarations. `cl_fold` checks the declarations one after the other. The code around them, about 190 instructions in `_start.s`, is called the *start code* on this page.

| Exit status | Meaning |
|---|---|
| 0 | Accepted. This is the only answer that the theorem gives a meaning to. |
| 1 | Rejected: a declaration is wrong, or the file is not an export. |
| 2 | Declined: the file uses something that Doppio does not support, such as `sorry`, Lean's placeholder for a missing proof. |
| 3 | No claim: a table or a stack inside Doppio is full. |
| 125 | No answer: the command line, the file or the memory was not in order. |

Doppio stores each different term once and refers to it by its place in memory, so two equal terms have the same place. It keeps results that it has already found. When a table is nearly full, it clears what the next declarations do not need. If a table still overflows, `cl_fold` starts over once and clears the tables more often. If that fails too, the answer is 3. Giving up is always allowed, because only the answer 0 makes a claim about the file.

## Checking one declaration

The figure follows the theorem `one_add_one` through the checker. The central step compares two terms by computing: the type of the proof, and the statement that the file claims.

{{fig:decl}}

Other kinds of declarations are treated as follows.

| Kind | What is checked |
|---|---|
| Theorem | As in the figure: the name and the statement, that the statement is a proposition, the type of the proof, and the comparison. |
| Definition | As a theorem, except that the type does not have to be a proposition. For a few operations on numbers, such as `Nat.add`, Doppio also checks that the definition computes as expected, because it later uses fast arithmetic in its place. |
| Opaque constant | As a definition. Later declarations cannot look at its value. |
| Inductive type | The rules that keep inductive types free of contradiction, and that the recursion in the file (`N.rec` for `N`) is the one that belongs to the type. |
| Axiom | Only the axioms of Lean itself are accepted. A file that uses `sorry` or any other axiom is never accepted. |

## The theorem

The theorem is called `Doppio.sound`. It is about one program file, `checker/bin/doppio`, and names it by its SHA-256, a 256-bit number computed from all its bytes.

```lean
theorem sound
    (h64 : System.Platform.numBits = 64) :
    Soundness binary 0xad803a392c206e5a⋯
```

(The number is cut short here.) `h64` assumes that Lean runs as a 64-bit program, as it does on any current computer. `Soundness` says, in words:

1. The SHA-256 of the program file is the given number.
2. For every command line there is a state in which Linux can start the program. Without this part, the next one would also hold for a program that can never be started.
3. From every such state, every run ends with an exit status, as long as Linux answers the system calls and nothing stops the process from outside. If the exit status is 0, then the program has read the file on its command line until Linux answered 0, which Linux does at the end of a file.

For the exit status 0 the theorem also says three things about the bytes that were read:

- con-leche's `checkDeclsPure` accepts them, with con-leche's own built-in declarations in front.
- The declarations have a model, whichever set theory of the required kind the sets are taken from (see section 9).
- No declared constant has the type `False` or `Empty`.

"Every run" covers each answer that Linux may give and each value that the processor leaves undefined.

The theorem leaves some things out. It gives no meaning to the exit statuses 1, 2, 3 and 125. It does not say how long a run takes, or what the program prints. It also cannot say that the file holds the theorem you had in mind: Doppio answers 0 for an empty file, because an empty file declares nothing. Whoever uses the answer has to look at the statements in the file.

A second theorem, `Doppio.safe`, says which memory the program touches. On every run it writes only to memory that it got from Linux itself and to 8 bytes of its stack. It reads only those, its own program file and the command line.

## How the proof is put together

The proof joins separately proved parts. The figure starts at the exit status 0 and follows them, one conclusion at a time, to the end of the theorem.

{{fig:chain}}

Nearly all of the work is in the step about the checker. This is the amount of Lean in the repository, including blank lines and comments:

| Folder | Contents | Lines |
|---|---|---|
| `ConLecheX86` | the proof about `cl_parse` and `cl_fold` | 1,930,000 |
| `Doppio` | the theorem, the start code, the bytes | 38,000 |
| `X86WP` | rules for reasoning about single instructions, calls and loops | 11,000 |

## From bytes to instructions

A processor reads bytes from memory, decodes them as an instruction, carries it out, and goes on to the next. The theorem describes this with two definitions in Lean. The *decoder* says which instruction a sequence of bytes is. The *semantics* says what each instruction does to the registers and the memory; it is taken from *Kraken*, a public Lean model of x86-64 by other authors. A *register* is one of the processor's sixteen 64-bit storage places.

The figure runs the first instructions of `doppio tiny.ndjson` in this way. The bytes are those of the program file, and the register values were recorded in a debugger.

The register `rsp` holds the address of the top of the *stack*, the memory in which Linux has put the command line. `ebx` is the lower half of `rbx`, and writing to it sets the upper half to 0; `ebp` and `r12d` are the same for `rbp` and `r12`. A *flag* is a single bit in the processor. After the comparison `cmpq %r14, %rbp` the *zero flag* is 1 if the two values are equal, and the *carry flag* is 1 if `rbp` is below `r14`. A conditional jump reads the flags. Addresses and bytes are written in hexadecimal.

{{fig:bytes}}

If the bytes at some address match no instruction in the decoder's table, the description does not say what happens next, and no proof could go past this point. So a proof that every run ends is also a proof that this never happens.

The rest of the proof is about the assembly text, which is easier to reason about than bytes. A Lean command reads the `.s` files into Lean. Lean then decodes every byte of the program's code and confirms that the result is the same list of instructions, with the same jump targets. (The six short routines that make the system calls are given to Lean directly as bytes.) Because of this comparison, the assembler and the linker that made the file do not have to be trusted.

## One function and its contract

The checker is proved function by function. For each assembly function there is a *contract*: what the caller has to provide, and what then holds when the function returns. The proof of a function may use the contracts of the functions that it calls.

`lps_has` is one of the shortest functions. It looks for a number in a list.

```asm
lps_has:
    xorl %ecx, %ecx  # i = 0
lps_has__loop:
    cmpq %rsi, %rcx  # i and the length
    jae lps_has__no  # i >= length
    # entry i and the number
    cmpl (%rdi,%rcx,4), %edx
    je lps_has__yes  # equal
    addq $1, %rcx    # i = i + 1
    jmp lps_has__loop
lps_has__yes:
    movl $1, %eax    # answer 1
    retq
lps_has__no:
    xorl %eax, %eax  # answer 0
    retq
```

The comments are added here; they call the content of `rcx` *i*. `xorl` of a register with itself gives 0. `(%rdi,%rcx,4)` is the memory at the address `rdi` + 4 · `rcx`, because each entry has 4 bytes. `jae` jumps if the first comparison found *i* not below the length, and `je` jumps if the two values were equal.

The contract says, in words: if `rdi` holds the address of a list of 32-bit numbers, `rsi` holds the length of the list and `edx` holds a number, then the function returns, with 1 in `rax` if the number is in the list and 0 if it is not. It reads only the list and changes only `rax`, `rcx` and the processor's flags. (`ecx` is the lower half of the register `rcx`, and `eax` that of `rax`.)

The proof of a loop needs an *invariant*, a statement that is true each time the loop starts again. Here it is: the number is not among the first `rcx` entries. It also needs a quantity that goes down each time, which shows that the loop ends. Here that is the number of entries that have not been looked at.

{{fig:loop}}

For a larger function, the contract names a Lean function and says that the assembly returns the same value. These Lean functions together are the *working model*: con-leche's algorithm, rewritten so that a term is referred to by its place in memory. So the proof about the checker has two halves, which meet at the working model. They are the first two rows of the table; the third is con-leche's own proof.

| Level | Example | Joined to the next level by |
|---|---|---|
| Assembly function | `whnf`, which computes a term until its outermost part is known | its contract: it returns what the model function returns, or ends the run with 1, 2 or 3 |
| Function of the working model | `whnfBodyH` | a *link* theorem: what the model accepts, con-leche accepts |
| con-leche's function | `whnf` | con-leche's own proof: what it accepts has a model |

In the end every function's contract is proved, and the final theorem about the checker has no open assumption about any of them.

## What has to be trusted

Lean has checked the proof. What remains is whether the statement describes the real world correctly. These are the main assumptions.

| Assumption | Why it is believed |
|---|---|
| The processor carries out instructions as Kraken and the decoder say. | Every kind of instruction in the program except the system call was run on a processor with random values and compared with Kraken. The decoder was compared with an assembler. |
| Linux answers the six system calls as described. | The program was run on Linux thousands of times under different conditions, and its calls were compared with the description. |
| `read` hands over the bytes of your file and answers 0 only at its end. | Linux does this. A program that intercepts system calls could break it. |
| Nothing else writes to the memory of the process. | The memory is private to the process, and Doppio starts no thread. |
| The definitions in the statement mean what a reader thinks: con-leche's parser, model and set theory. | They can be read. `VERIFY.md` in the repository lists the files in order. |
| A set theory of the required kind exists. | It is the usual set theory, extended with an endless sequence of ever larger *universes*, sets that are big enough to do mathematics in. No proof in Lean can show that it exists. |
| Lean's own kernel, the part of Lean that checks proofs, is right about this proof. | con-leche and Doppio check the same proof as well. |

The assembly, the assembler, the algorithm and the proof itself do not have to be trusted or read.

The description of Linux is written as a contract too. For each system call it lists every outcome that Linux may choose, and the theorem has to hold for all of them. In the figure you choose the outcomes of `read`.

{{fig:read}}

## Checking the proof yourself

The script `check.sh` repeats the whole verification from the source. It needs a large machine, with tens of gigabytes of memory, and a long time. The figure shows its seven steps and which of them notices a given fault.

{{fig:check}}

Beside the proof there are tests of what a proof cannot reach.

| Test | What it compares |
|---|---|
| `checker/forms` | the semantics and the decoder with a real processor and an assembler |
| `checker/start-tests` | the contract of the system calls with a real Linux |
| Checker CI | the SHA-256 of the program, and its answers on the Lean Kernel Arena, a public collection of test files for proof checkers, on every pull request |
| `tools/check-planted` | the answers of `check.sh` on small projects that are wrong in one way each |

# Part 2: Multithreaded Doppio

## Dividing the work

Multithreaded Doppio is the program `doppio-par`. It uses several processes, each with a single thread. A process that checks one part of the list is called a *worker* here.

A theorem can be used before its proof has been checked, because a later declaration needs only its name and statement in the environment. So different processes can check the proofs. This saves time because most of the time goes into proofs: on three libraries that come with Lean, they took between 68 and 80 percent of the time in `cl_fold`. Recording declarations in the environment took at most 0.3 percent.

Each worker gets a *range* of positions, from LO up to but not including HI. Before LO it only records theorems, ordinary definitions and ordinary opaque constants. From LO on it checks everything in full. At HI it stops. Some declarations are checked in full by every worker that reaches them, because the checker builds on them: inductive types, axioms, quotient types (Lean's built-in types of equivalence classes), and definitions with special names such as `Nat.add`.

{{fig:split}}

A worker's yes has a condition: if everything before the worker's range is right, its range is right. In the altered file the last worker may say yes to `sum_again`, whose proof is the wrong theorem `one_add_one`. The worker that owns `one_add_one` says no, and one no makes the final answer a no.

With a gap between two ranges, all workers can say yes to a wrong file. The program is written so that its ranges have no gap, and the proof will have to show this. Where the cuts are placed only affects the speed. The rule of the figure was compared with the real program, changed so that the cuts and the gap could be forced. All 627 combinations that were tried gave the same final answer.

## The recombination theorem

The step from the workers' answers to the whole file is a theorem about con-leche alone, and it is proved. It starts from a definition of what a worker's yes says:

```lean
def WorkerClaim
    (pins : List NatOpPinSet)
    (ds : List Declaration)
    (own : Nat → Prop) : Prop :=
  ∀ k (hk : k < ds.length), own k →
    PureRun pins (ds.take k)
      Env.empty (envAt ds k) →
    ∃ E', checkDecl .verified
      (pureOps .verified) pins
      (envAt ds k) ds[k] = .ok E'
```

The sign `∀` means “for all”, `∃` means “there is”, `→` between statements means “if ... then”, and `.ok E'` is a result without an error. `.verified` selects the way of checking that con-leche's proof is about. In words: for every position `k` that the worker owns, if con-leche accepts the first `k` declarations, then con-leche accepts declaration `k` as well. `envAt ds k` is the environment after the first `k` declarations, and `PureRun` says that con-leche goes through them without an error.

The theorem `recombine` has two assumptions: every position is owned by some worker, and every worker's claim holds. Its conclusion is that `checkDeclsPure` accepts the whole list. The proof goes through the positions in order.

{{fig:recombine}}

The variant `recombine_loop` has the form that the program needs: it assumes that each range ends where the next one starts and that the last one ends at 2⁶⁴ − 1. That the program really makes such ranges is a separate statement, which is not proved yet. The file `Recombine.lean` was compiled again for this page. Lean accepts it, and the theorems use only Lean's three standard axioms, `propext`, `Quot.sound` and `Classical.choice`.

## Parent and children

`doppio-par` runs the start code, parses the file once, and then makes one *child* process for each range. A child is a copy of the parent, with the parsed file already in its memory. It calls `cl_fold` for its range and leaves with the answer as its exit status. The parent waits for the children and combines their answers.

This takes three more kinds of system calls. `clone` makes the copy; it returns the child's process number to the parent and 0 to the child. `wait4` waits until a given child has ended and reports how, as a number called the *status word*. If the child ended by itself, the status word is 256 times its exit status. If a signal ended it, the lowest byte is not 0. `prctl` asks Linux to kill the child if the parent ends first.

{{fig:fork}}

The final answer is 0 only if every child was started, was waited for, ended by itself, and left with 0. Otherwise the first range that is not 0 decides: 1, 2 and 3 are passed on, and anything else becomes 125.

The ranges are made from the last to the first. The variable HI starts at 2⁶⁴ − 1. After each `clone`, HI is set to the LO that was just used, and the first range always has LO = 0. The ranges therefore cover everything, whatever cuts the program picks. This order was chosen so that the coverage can be proved as a loop invariant.

The program estimates the time from the size of the terms and cuts the list into ranges of about equal time. It starts one child for about every 2 MB of the file, and at most four unless the option `--jobs` says otherwise. So it checks the small example without any children. `doppio-par-test` is a build that starts children for a file of any size. The figures use cuts set by hand.

An earlier version of Multithreaded Doppio was a Python script that started several copies of the checker. In a test it gave a wrong yes: when it was started with its standard input or output closed, it read an empty input, and an empty input is accepted. The mistake was fixed, but the planned proof would not have covered a Python script, so it could not have ruled out other mistakes in it. This is why a single assembly program now does the work.

## The changes to the assembly

`doppio-par` is built from Doppio's assembly with four files replaced. The other files, among them the parser and everything that checks a term, are the same.

| File | Change |
|---|---|
| `cl_entry.s` | five more instructions at the start of `cl_fold`, which store the range |
| `decl_kind.s` | before LO, theorems, ordinary definitions and ordinary opaque constants go straight to the routine that records them |
| `_start.s` | the option `--jobs`, the choice of the cuts, starting the children and waiting for them |
| `os.s` | routines for the three new system calls |

These are the five instructions in `cl_fold`. LO arrives in the register `rdx` and HI in `rcx`. The register `r14` holds the address of the checker's state.

```asm
movq %rdx, 2560(%r14)  # keep LO
movq 1200(%r14), %rax  # the length n
cmpq %rcx, %rax        # n and HI
cmovaq %rcx, %rax      # min(n, HI)
movq %rax, 1200(%r14)  # new length
```

The first instruction stores LO in an unused place of the state. The others lower the number of declarations to HI if it is larger, so that the loop stops there. In `decl_kind`, the stored number is counted down by one for each declaration, and full checking starts when it is 0. The original program file, `checker/bin/doppio`, is unchanged, so its theorem still holds.

## What is proved and what is missing

`doppio-par` is tested but not verified. A 0 from it does not carry Doppio's guarantee. For a verified answer, run `doppio`. The table follows the links of the proof and compares the two programs.

| Link in the proof | `doppio` | `doppio-par` |
|---|---|---|
| The bytes are the assembly program | proved | not started |
| The start code: exit status 0 means that the checker answered 0 | proved | not started; it must also show that the ranges join up and that every child is waited for |
| A yes from `cl_fold` means that con-leche accepts | proved, for the whole list | not started; for a range, a yes has to mean `WorkerClaim` |
| If the ranges join up and each claim holds, con-leche accepts the whole list | not needed | proved (`recombine_loop`) |
| What con-leche accepts has a model | proved | the same theorem applies |
| Contract of the system calls | six calls, compared with Linux in tests | three more calls, as a draft that is not yet compared |

The work left is planned in this order. The first step is to prove, for the working model, that a run which skips the checks before LO and accepts satisfies `WorkerClaim`. Then the changed assembly functions get new contracts. Last come the start code with its children, and the bytes.

The final statement is already written in Lean, as `SoundnessPar`. It is a definition and nothing proves it yet. For the exit status 0 it concludes the same as `Doppio.sound`. It describes the runs of the parent together with its children. The difficult clause is what the parent learns from `wait4`. The draft says: any property of the exit status that has been proved for every run of the child holds for the number that `wait4` reports. So if it is proved that a child ends with 0 only when its claim holds, a reported 0 gives the parent that claim.

A finished proof would add one thing to the list of assumptions: that Linux carries out `clone`, `wait4` and `prctl` as the contract says.

Until then there are tests, in `checker/par/test.py`. They compare `doppio-par` with `doppio` on the 238 files of the Lean Kernel Arena with 1, 2, 3, 4 and 16 workers. For two correct files they make each definition and theorem wrong in turn, so that the errors also fall on the places next to a cut. They kill children and the parent, and make system calls fail. These tests were not run again for this page.

## Speed and memory

The times are medians of seven runs on a cloud machine with four processors. They come from the repository's README and were not measured again for this page. `Init` and `Lean` are libraries that come with Lean 4.37.0.

| Program | `Init` (369 MB) | `Lean` (811 MB) | Memory for `Lean` |
|---|---|---|---|
| `doppio` | 2.3 s | 4.2 s | 2.7 GiB |
| `doppio-par`, 2 workers | 1.9 s | 3.2 s | 4.3 GiB |
| `doppio-par`, 4 workers | 1.5 s | 2.4 s | 5.9 GiB |

With four workers, `doppio-par` is about 1.5 times as fast as `doppio` on `Init` and 1.75 times on `Lean`. The main limit is the parsing: one process reads and parses the whole file, which is about a fifth of the work, before any child exists. Each worker also records what comes before its range and checks the inductive types there. Each worker needs memory of its own for the results that it keeps, so the total grows with the number of workers.

For Mathlib, the largest library of formal mathematics in Lean, only the original has been measured: 55.76 seconds and 10.65 GiB on one processor.

## Sources

The facts on this page come from the source files and documents of the repositories below, read at the commits that the fork pins.

- [Doppio](https://github.com/leanprover/doppio), the original: README, `VERIFY.md` and `PROOFS.md`
- [Multithreaded Doppio](https://github.com/Oren-H/multithreaded-doppio): [the plan](https://github.com/Oren-H/multithreaded-doppio/blob/main/PLAN-parallel.md), [the parallel program](https://github.com/Oren-H/multithreaded-doppio/blob/main/checker/par/README.md), [the recombination theorem](https://github.com/Oren-H/multithreaded-doppio/blob/main/par/DoppioPar/Recombine.lean), [the draft contract](https://github.com/Oren-H/multithreaded-doppio/blob/main/par/DoppioParOs/Contract.lean)
- The theorem: [`Statement.lean`](https://github.com/leanprover/doppio/blob/main/Doppio/Headline/Statement.lean), [`Process.lean`](https://github.com/leanprover/doppio/blob/main/Doppio/Headline/Process.lean), [`Os.lean`](https://github.com/leanprover/doppio/blob/main/Doppio/Start/Os.lean)
- [con-leche](https://github.com/leanprover/con-leche), the checker that Doppio's theorem refers to, and its proof
- [Kraken](https://github.com/AeneasVerif/kraken), the Lean model of x86-64
- [Lean Kernel Arena](https://arena.lean-lang.org), the public tests
