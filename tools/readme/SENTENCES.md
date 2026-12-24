# What stands behind each sentence of README.md

`README.md` stays the same from version to version, but for the SHA-256 of the binary. So its sentences have to be true of
every version, and before a version goes out each one is held against it. This page is the list: a sentence that says a
fact names one or more *rows*, and a row is one thing that a program looks at, with the answer that has to come. If a
row brings another answer, the version does not go out.

Every row has been tried on a page, a tree or a binary in which this one thing was made false on purpose, and nothing
else: the program has to refuse it at that row. So a row that could not fail would be seen.

These are tests, and not part of the proof. The programs are part of the tool that puts a version of this repository
together; they are not in it. What you can run yourself is `check.sh` (`VERIFY.md`), `checker/start-tests/`,
`checker/forms/` and `checker/build-start.sh`.

## The sentences

A sentence with the word *none* in the last column explains, advises or announces, and says no fact about this
repository. Sentences that no program can show are not in the table: who made this, and how.

| Sentence of `README.md` | What it says | Rows |
|---|---|---|
| Doppio is a program that checks Lean proofs, and its own machine code comes with a Lean proof: | the program checks proofs, and there is a Lean theorem about its own bytes | `later.reader-checked` `page.sha-is-binary` |
| **when Doppio says yes to a file, the theorems and definitions in it have a model in every set theory, and none of them proves `False`.** | the theorem in one sentence | `later.reader-checked` `later.statements-pinned` `page.statement-files-as-read` `others.model-in-words` `others.line-three-in-its-terms` |
| Why that matters: a checked proof is as good as the program that checked it. | why it matters | none |
| [con-leche](https://github.com/leanprover/con-leche) is a proof checker written in Lean, with a Lean proof that what it accepts has such a model, and so no contradiction. | con-leche is a checker written in Lean, with that theorem of its own | `others.lean-program-with-proof` `others.con-leche-commit` `others.con-leche-unchanged` |
| But a Lean program has to be compiled before it runs, and the compiler and the runtime are not part of that proof. | the compiler and the runtime are no part of con-leche's proof: its theorem is about the Lean program | `others.lean-program-with-proof` |
| Doppio carries the guarantee to the end: its theorem is about the bytes of the finished program file. | the theorem is about the bytes of the file | `later.reader-checked` `page.sha-is-binary` `page.statement-files-as-read` |
| An example. | a heading | none |
| Lean can write a theorem, with everything it rests on, into a file for proof checkers, an *export*. | leanexport writes a theorem with all it rests on into a file | `example.two-prints-verdict-0` `example.export-holds-what-it-rests-on` |
| Take these two lines as `Example.lean` in a Lean project with the Lean version of this repository's `lean-toolchain`; `doppio` below is `checker/bin/doppio`. | the page's own two lines compile with the Lean of lean-toolchain | `example.page-blocks` `page.paths` `example.two-prints-verdict-0` `example.hole-prints-verdict-2` |
| The first line prints `verdict 0` and ends with the exit status 0: | the first command: verdict 0, status 0 | `example.two-prints-verdict-0` |
| Doppio's yes. | the same | `example.two-prints-verdict-0` |
| The second prints `verdict 2`: not accepted. | the second command: verdict 2 | `example.hole-prints-verdict-2` |
| (The answer is about the export: | the answer is about what the export holds | `example.hole-not-in-two` |
| `hole` is not in `two.ndjson`. | `hole` is not in two.ndjson | `example.hole-not-in-two` `example.export-holds-what-it-rests-on` |
| So spell the name right: for one that does not exist, `leanexport` prints an error and still exits with 0, and Doppio says yes to the nearly empty file.) | a misspelt name: leanexport prints an error, exits with 0, and the nearly empty file gets the yes | `example.misspelt-name` |
| Doppio checks by con-leche's rules, with an algorithm of its own. | con-leche's rules: what it accepts, con-leche accepts (that the algorithm is its own no program shows) | `later.reader-checked` `later.statements-pinned` |
| It is assembly and nothing else. | the binary comes from the assembly files alone | `page.made-again` `page.start-in-assembly` `start.static` |
| They also designed the algorithm and wrote the tests and the proofs, these in part after the proofs of con-leche and con-ron ("Licences"); a human started and steered the work. | in part after the proofs of con-leche and con-ron (the rest no program shows) | `others.derived-in-part` |
| There is one theorem to read, `Doppio.sound` in `Doppio/Headline.lean`. | one theorem, at that place | `page.one-theorem` `page.names-in-files` `page.paths` `page.lean-text` |
| It is about one file, `checker/bin/doppio`, named by its SHA-256, which stands in the Lean text of the theorem below (`sha256sum checker/bin/doppio` prints it). | the theorem names one file by its SHA-256, and it is the file in checker/bin | `page.sha-is-binary` `page.one-sha` `page.lean-text` `page.paths` |
| In words: | an announcement | none |
| **Every run ends,** as long as Linux answers its system calls and nothing, a signal for example, stops the process. | clause: every run ends | `later.reader-checked` `later.statements-pinned` `page.lean-text` `page.statement-files-as-read` `others.kraken-tree` |
| **And if it ends with the exit status 0,** then Doppio has read the file on its command line to the end, and: | clause: status 0, and the file was read to its end | `later.reader-checked` `later.statements-pinned` `page.lean-text` `page.statement-files-as-read` |
| 1. con-leche accepts it: its parser reads those bytes as a list of declarations, and its checking function accepts the list, together with con-leche's own built-in definitions; and, in every set theory (see "What you trust"): | clause 1: con-leche's parser and checking function accept it | `later.reader-checked` `later.statements-pinned` `page.lean-text` `page.statement-files-as-read` `others.built-in-definitions` |
| 2. the declarations have a model: there is a set for each of their constants (an unused `sorryAx` apart, see below), such that each constant is a member of what its type denotes, each definition is what its value denotes, and each recursor computes by its rules; | clause 2: the declarations have a model | `later.reader-checked` `later.statements-pinned` `page.lean-text` `page.statement-files-as-read` `others.model-in-words` `others.constants-of` |
| 3. none of these constants has the type `False` or the type `Empty`. | clause 3: no constant of the type False or Empty | `later.reader-checked` `later.statements-pinned` `page.lean-text` `page.statement-files-as-read` `others.line-three-in-its-terms` |
| A model is the usual way to show that there is no contradiction: in a model `False` is the empty set, so nothing can prove it. | in a model of con-leche's kind False is the empty set | `others.model-is-false-empty` |
| If you do not know con-leche you can skip line 1: lines 2 and 3 need its parser and its definition of a model, not its checker. | lines 2 and 3 are written without the checking function | `page.lines-two-three-without-checker` |
| But line 1 says more: it also rules out `sorry` (next paragraph) and names that are not declared. | the checking function refuses sorry and names that are not declared | `others.undeclared-names-refused` `example.sorry-anywhere-status-2` `example.undeclared-name-not-accepted` `later.reader-checked` `later.statements-pinned` |
| Its checking function is con-leche's plain one; con-leche's program runs a faster form, with theorems of its own. | the theorem has con-leche's plain function; its program runs a faster one, with theorems | `others.plain-and-faster-form` |
| **What about `sorry` and axioms?** A file that uses `sorry` anywhere is never accepted, nor is one with an axiom that is not Lean's own. | sorry anywhere: never accepted; an axiom not Lean's own: never accepted | `others.accepted-axioms` `example.sorry-anywhere-status-2` `example.own-axiom-status-2` `later.reader-checked` `later.statements-pinned` `others.sorry-ax-allowed-unused` |
| (Lean's own are accepted: | the axioms that are accepted | `others.accepted-axioms` `example.propext-accepted` `example.classical-choice-accepted` `example.quot-sound-accepted` |
| `propext`, `Classical.choice`, `Quot.sound` and three about compiled code that earlier versions of Lean had. | exactly these six | `others.accepted-axioms` `example.propext-accepted` `example.classical-choice-accepted` `example.quot-sound-accepted` `example.trust-compiler-accepted` `example.of-reduce-bool-accepted` `example.of-reduce-nat-accepted` |
| `native_decide` adds others, and a file with one of those is not accepted.) This follows from line 1; that the status is then 2 is what our tests show. | native_decide: not accepted; the status is 2 in the tests | `others.accepted-axioms` `example.native-decide-status-2` `example.sorry-anywhere-status-2` `example.own-axiom-status-2` `later.reader-checked` `later.statements-pinned` |
| Lean's library declares the axiom behind `sorry`, `sorryAx`, so the export of a whole module contains it even when nothing uses it. | the export of a whole module holds sorryAx though nothing uses it | `example.library-declares-sorry-ax` `example.library-module-with-sorry-ax-accepted` `example.ordinary-module-with-sorry-ax-accepted` |
| Doppio allows it, with whatever type the file writes for it, as long as nothing in the file uses it. | an unused sorryAx is allowed with any type, a used one is not | `others.sorry-ax-allowed-unused` `example.unused-sorry-ax-any-type-accepted` `example.used-sorry-ax-status-2` `later.reader-checked` `later.statements-pinned` |
| Lines 2 and 3 are about every other constant (`constantsOf` in the Lean text below). | constantsOf leaves out sorryAx alone | `others.constants-of` `page.names-in-files` `page.lean-text` |
| In Lean, the theorem and the definition `Doppio.Soundness` (`Doppio/Headline/Statement.lean`): | the text below is that of the tree | `page.lean-text` `page.paths` |
| The part with `∃ p, Entry` says that for every command line (no zero byte inside an argument, fewer than 2^32 arguments and bytes) there is a state that fits our description of how Linux starts the program; so the rest is not an empty statement. | the clause with Entry: a state for every command line | `page.lean-text` `page.statement-files-as-read` `later.reader-checked` |
| "Every run" (`Eventually`) means every answer that Linux may give, a short read or an error at any point, and every value that the processor leaves undefined. | Eventually: every answer of Linux, every undefined value | `page.statement-files-as-read` `page.lean-text` `others.kraken-tree` |
| All of the proof is Lean source: this repository, with a copy of Kraken (below) in `kraken/`, and con-leche, which Lake fetches at a fixed commit. | all of the proof is Lean source: this tree, Kraken's copy, con-leche at a fixed commit | `later.reader-checked` `page.kraken-folder` `page.con-leche-fetched` `others.con-leche-commit` `others.kraken-commit` |
| Kraken and con-leche are as their authors publish them. | Kraken and con-leche are unchanged | `others.kraken-tree` `others.con-leche-unchanged` |
| The proof uses the axioms `propext`, `Quot.sound` and `Classical.choice` and no other. | the three axioms and no other | `later.reader-checked` |
| Not the proof: | a heading in words | none |
| Lean checked it. | Lean checked the proof | `later.reader-checked` |
| What is left is whether the statement says what you think, and whether your computer behaves as it assumes. | what is left to the reader | none |
| You trust that / Read it in / What speaks for it | the head of a table | none |
| the processor does with an instruction what our description says / [Kraken](https://github.com/AeneasVerif/kraken), a public Lean model of x86-64; our decoder, `Doppio/Bytes/Decode.lean`, a short file; a line of ours for the conditional jump, in `Doppio/Headline/Process.lean` / every instruction form of the binary but `syscall` was tested on a processor, the decoder against an assembler (`checker/forms/README.md`) | the instruction semantics is Kraken's; decoder and jump are ours; every form but syscall tested on a processor, the decoder against an assembler | `later.forms` `page.names-in-files` `page.short-files` `page.paths` `page.statement-files-as-read` `others.kraken-tree` `others.kraken-model-of-x86` |
| the processor runs the bytes of the file / `fetch` in `Doppio/Headline/Process.lean` / the program file asks Linux to map its code without permission to write: a write there would end the process, which is not a yes. Our description leaves that permission out; it takes every instruction from the file | the code is mapped without permission to write; the description takes instructions from the file | `start.segments` `page.names-in-files` `page.statement-files-as-read` `page.paths` `start.a-write-to-code-ends-a-process` |
| Linux does what we say at the system calls that Doppio makes: `openat`, `read`, `mmap`, `madvise`, `write`, `exit_group` / `Doppio/Start/Os.lean`, `Doppio/Start/CommandLine.lean`; their numbers and registers: `syscall` in `Doppio/Headline/Process.lean` / tests of the binary on Linux (`checker/start-tests/README.md`) | these six system calls and no other, described at these places, tested on Linux | `start.six-calls` `start.tests` `page.names-in-files` `page.paths` `page.statement-files-as-read` |
| `read` hands over the bytes of your file / no Lean statement says it / Linux does. A tracer or a filter in between can break this: it can answer the first `read` with 0, and Doppio accepts an empty input; it can lie about new memory, or write into the process. One that only refuses calls does no harm | what a tracer or a filter can break, and what it cannot | `start.tests-filter` `page.statement-files-as-read` `start.refusing-calls-does-no-harm` `page.paths` `start.tests-answers` `start.a-tracer-can-write-into-it` `start.a-tracer-can-lie-about-memory` |
| nobody else changes the memory of the process / `step` in `Doppio/Headline/Process.lean` / the memory is private, and Doppio starts no thread. Not in our description are page permissions, signal handlers and the alignment-check flag: a forbidden access ends the process, which is not a yes, and Linux starts every program without handlers and with the flag off | private memory, no thread; what the description leaves out | `start.private-memory` `start.one-thread` `page.names-in-files` `page.statement-files-as-read` `start.no-handlers-flag-off` `page.paths` `start.a-forbidden-access-ends-a-process` |
| Linux starts the process in the state we describe / `Entry` in the same file, `ArgsAt` in `Doppio/Start/CommandLine.lean` / in every start on Linux that we traced each condition held. If the arguments nearly fill the stack that Linux allows, Linux can end the process when Doppio stores its first bytes there; that is not a yes | the state at the start is as described, in every start that was traced; a nearly full stack | `start.tests-entry` `start.tests-cmdline` `start.arguments-fill-the-stack` `page.names-in-files` `page.statement-files-as-read` `start.state-at-start` `page.paths` |
| the file you run is the file of the theorem / `Doppio/Headline/File.lean`, `Doppio/Bytes/Sha256.lean`, two short files / `check.sh` puts the SHA-256 of the file on your disk into the statement, and fails if the theorem is about another one; that names one file as long as nobody can make two with one SHA-256 | check.sh puts the disk file's SHA-256 into the statement and fails for another file | `page.check-sh-does` `page.check-sh-refuses-another-file` `page.short-files` `page.paths` `later.reader-checked` `later.check-planted` |
| the conclusion means what you think / con-leche: `ConLeche/Frontend/ExportC.lean` (the parser), `ConLeche/IsModel.lean`, `ConLeche/SetTheory/` / line 2 is the conclusion of con-leche's own main theorem, word for word; line 3 is ours, in con-leche's terms | line 2 is the conclusion of con-leche's main theorem word for word; line 3 is ours | `others.conclusion-word-for-word` `others.line-three-in-its-terms` `others.con-leche-paths` |
| a set theory exists: Zermelo-Fraenkel with an endless chain of universes / con-leche: `ConLeche/SetTheory/` / it is believed, and no proof in Lean can show it; con-leche's theorem needs it too | con-leche's set theory: Zermelo-Fraenkel with an endless chain of universes; its theorem needs it too (that such a theory exists is a belief: no program shows it) | `others.set-theory` `others.con-leche-needs-it-too` `others.con-leche-paths` |
| Lean's kernel is right about the proof / the kernel, and the three axioms `propext`, `Quot.sound` and `Classical.choice` / `check.sh` gives the proof to con-leche too, and to Doppio: two voices more, neither of them needed | the three axioms; con-leche and the program are given the proof too | `later.reader-checked` `page.check-sh-does` |
| You need not trust, or read, the assembly, the assembler, the linker, the algorithm, the tool that reads the assembly into Lean, or any lemma. | the statement is read with none of them in sight | `later.reader-checked` `later.statements-pinned` `page.statement-files-as-read` |
| **None of these makes a yes wrong.** | no limit makes a yes wrong: the theorem has no exception | `later.reader-checked` `later.statements-pinned` `page.statement-files-as-read` |
| *For you to look at:* | a heading | none |
| - **Which theorems are in the file.** Accepted means that they are right, not that they are the ones you want. | accepted means right: the theorem | `later.reader-checked` `later.statements-pinned` `page.statement-files-as-read` |
| Look up the theorem you care about and the definitions it uses; no checker can do that for you. con-leche can compare it with a statement of yours (`VERIFY.md`, "By hand"). | con-leche can compare with a statement: VERIFY.md, By hand | `page.verify-places` `later.reader-checked` `others.con-leche-compares` `later.by-hand` |
| Make sure, too, that the export went well (see the example above): a yes to a file that declares less than you wanted is true, but about less. | a yes to a file that declares less is true of what it declares | `later.reader-checked` `later.statements-pinned` `page.statement-files-as-read` `example.misspelt-name` |
| - **Which bytes Doppio got.** If another program changes the file while Doppio reads it, the yes is about the bytes that Doppio read. | the theorem speaks of the bytes that were read | `page.statement-files-as-read` `start.tests-replace` `start.tests-answers` |
| - **Lean has to be a 64-bit program.** This is about the Lean that reads the theorem; Doppio itself runs no Lean. | the premise is about the Lean that reads the theorem; the program runs no Lean | `page.lean-text` `start.static` `later.reader-checked` `page.start-in-assembly` `page.made-again` |
| It is the theorem's one premise, `h64`, and true of Lean on 64-bit systems (`#eval System.Platform.numBits`). con-leche's parser counts bytes with a machine word. | h64 is the one premise; con-leche's parser counts bytes with a machine word | `page.lean-text` `others.parser-machine-word` `others.sixty-four-bit-premise` `later.reader-checked` `later.statements-pinned` |
| *What can cost an answer.* What can go into a run is bounded: the tables that Doppio works in get their sizes when it starts. | the tables get their sizes at the start | `limits.tables-sized-at-start` |
| These are the kinds of limits that we know, and what happens at each. | the kinds of limits and what happens at each | `limits.all-kinds` |
| A large library such as Mathlib stays within all of them. | Mathlib stays within all of them | `later.arena-mathlib` |
| - **What Doppio does not support** (status 2, declined). | not supported: status 2 | `example.sorry-anywhere-status-2` `example.own-axiom-status-2` `limits.long-number-declined` `example.native-decide-status-2` `limits.operation-without-its-companions` |
| A file that uses `sorry` or an axiom that is not Lean's own; an operation on natural numbers such as a left shift or a bitwise `and`, when the file does not also hold the other operations that con-leche checks it against (con-leche declines it, too); and a computation with very long numbers: many operations have a largest size, and Mathlib stays below these sizes. | sorry, a foreign axiom, an operation without the others that con-leche checks it against, very long numbers: declined; many operations have a largest size; Mathlib stays below | `example.sorry-anywhere-status-2` `example.own-axiom-status-2` `limits.operation-without-its-companions` `limits.long-number-inside` `limits.long-number-declined` `later.arena-mathlib` |
| (A power with a very large exponent, and a left shift, a sum, a product or a successor whose result would be longer than con-leche allows, can be rejected, status 1; con-leche then rejects them too.) | very large numbers in five operations: can be rejected, status 1; con-leche then rejects them too | `limits.power-too-large` `limits.power-inside` `limits.numbers-beyond-con-leche` `others.large-power-rejected` `example.very-large-power-status-1` `limits.very-large-numbers-not-always` |
| - **An export that another program wrote.** `leanexport` numbers the names, universe levels and expressions of an export one after the other, and defines `Char.ofNat` before the first use of a string. | leanexport numbers one after the other and defines Char.ofNat before the first string | `others.export-order` `example.export-numbers-in-order` `example.export-char-of-nat-before-string` |
| Doppio reads other orders, spellings and blanks as well, but not every one. | other orders, spellings and blanks are read, not every one | `limits.other-order` `limits.other-spelling` `limits.blanks` `limits.string-before-char-ofnat` |
| A string before `Char.ofNat`, or a very long number where the format has a short one, is declined (status 2); an empty line is rejected (status 1), as con-leche rejects it. | a string before Char.ofNat: 2; a very long number: 2; an empty line: 1, as con-leche | `limits.string-before-char-ofnat` `limits.long-number-in-the-format` `limits.empty-line` `others.empty-line-rejected` `example.empty-line-status-1` `example.string-accepted` |
| - **Too many terms or declarations** (status 3, "no claim", or status 2). | full tables: status 3, or status 2 | `limits.table-of-declarations` `limits.too-many-expressions` |
| The different terms, names and texts of a file, its declarations, and the terms of a single declaration have to fit into tables, and a single string has a largest size, too. | terms, names, texts, declarations, one declaration's terms, one string: each has a table or a size | `limits.tables-inside` `limits.table-of-declarations` `limits.table-of-terms` `limits.table-of-names` `limits.one-declaration` `limits.escaped-string` `limits.long-string` `limits.long-line-at-the-end` |
| When one of these tables is full, Doppio ends with the status 3; when the file has more expressions than Doppio can number, it declines the file, status 2. | a full table: 3; more expressions than it can number: 2 | `limits.table-of-declarations` `limits.table-of-terms` `limits.table-of-names` `limits.too-many-expressions` `limits.one-declaration` |
| The same holds for the memory that one declaration needs while it is checked: when it runs out, the status is 3, and a larger `N` can help ("Use it"). | one declaration's memory: 3, and a larger N can help | `limits.one-declaration-memory` `limits.one-declaration-larger-n` |
| In a proof that a program built, a variable can also be used too many binders away from the place where it is bound; the status is then 3, too. | a variable too many binders away: 3 | `limits.far-variable` |
| - **A computation can be too deep** (status 3). | too deep: 3 | `limits.too-deep` |
| Steps that wait for one another, each inside the one before, are kept on a stack of a fixed size. | the stack has a fixed size | `limits.too-deep` `limits.deep-inside` |
| When it is full, Doppio ends with the status 3. | when it is full: 3 | `limits.too-deep` |
| - **A run can take longer than anyone can wait** (no answer and no status). | some runs give no answer | `limits.no-answer-small-file` |
| That every run ends is proved; how long it takes, and with how much memory, is not. | that every run ends is proved; how long is not | `later.reader-checked` `later.statements-pinned` `page.statement-files-as-read` `others.kraken-tree` |
| Doppio keeps the results that it has found, as long as there is room. | results are kept while there is room | `limits.kept-results` `limits.doubling` |
| A result for which there is none has to be found again each time it is needed, and that can double the work at every further step. | a lost result is found again: the work doubles at each step | `limits.doubling` |
| A small file is normally answered at once; but we know small, correct files, made for the purpose, on which Doppio had no answer when we stopped it. | small files at once; known small correct files without an answer | `limits.small-file-at-once` `limits.no-answer-small-file` `limits.no-answer-file-is-correct` |
| A yes on such a file is as good as any other; it can be late, or never come. | a yes on such a file is a yes: the theorem has no exception | `later.reader-checked` `limits.late-yes` |
| Stopping such a run loses nothing but the answer. | no call of the program writes a file: a stopped run leaves nothing behind | `start.six-calls` |
| - **A process can be stopped, or wait.** "Every run ends" holds as long as Linux answers and nothing stops the process. | the clause holds as long as Linux answers and nothing stops the process | `page.statement-files-as-read` `start.tests-errors-125` `later.reader-checked` `others.kraken-tree` |
| It can wait for ever, on a pipe nobody writes to or on a terminal. | it waits on a pipe that nobody writes to | `start.waits-on-a-pipe` |
| A signal can end it: from outside, for lack of memory, or from its own `write` when nobody reads its output. | a signal ends it, and its own write to a closed pipe | `start.signal-ends-it` `start.sigpipe` `start.no-memory-ends-it` |
| Nearly every correct file that we tried gets a yes, Mathlib and Doppio's own proof among them. | nearly every correct file gets a yes; Mathlib and its own proof among them | `later.arena-nearly-every` `later.arena-mathlib` `later.own-proof` `example.same-as-con-leche` |
| On the [Lean Kernel Arena](https://arena.lean-lang.org), a public collection of tests for proof checkers, Doppio gives no wrong answer. | no wrong answer on the arena | `later.arena-no-wrong` |
| We know no file that con-leche accepts and Doppio rejects (status 1): where Doppio gives up, it says so with the status 2 or 3, or it runs on without an answer. | no known file that con-leche accepts and the program rejects | `limits.no-false-rejection` `example.none-that-con-leche-accepts-is-rejected` `later.arena-no-false-rejection` `example.same-as-con-leche` `limits.all-kinds` |
| This paragraph says what we saw when we tried. | what the paragraph is | none |
| What is proved is the meaning of the status 0 ("What is guaranteed"). | what is proved is the meaning of status 0 | `page.lean-text` `later.statements-pinned` |
| FILE is an export as `leanexport` writes it, a program that comes with Lean; the format is that of the project `lean4export`, and Doppio does not look at its version number. | leanexport comes with Lean; the version number of the format is not looked at | `others.leanexport-comes-with-lean` `example.format-version-not-looked-at` `example.leanexport-comes-with-lean` |
| FILE may be a pipe. | FILE may be a pipe | `example.pipe` `start.tests-pipe` |
| Doppio runs on x86-64 Linux, on one thread. | x86-64 Linux, one thread | `start.static` `start.one-thread` `page.made-again` |
| The program's own messages still call it `leap`. | the binary's messages carry the old name | `page.messages-name` |
| Exit status / What the program means by it | the head of a table | none |
| 0 / accepted: the theorem applies | status 0 | `example.two-prints-verdict-0` `later.statements-pinned` `example.small-theorem-accepted` `example.verdict-line` |
| 1 / rejected: a declaration is wrong, or the file is not an export (one exception, very large numbers: "Limits") | status 1: a wrong declaration, no export; the one exception: very large numbers | `limits.wrong-proof` `example.no-export-status-1` `limits.power-too-large` `example.wrong-declaration-status-1` `example.very-large-power-status-1` `limits.numbers-beyond-con-leche` |
| 2 / declined: the file uses something Doppio does not support, such as `sorry` or a very long number, or has more expressions than Doppio can number | status 2 | `example.sorry-anywhere-status-2` `limits.long-number-declined` `limits.too-many-expressions` |
| 3 / no claim: a table or a buffer ran full, or a term is beyond what Doppio's layout can hold | status 3 | `limits.table-of-declarations` `limits.escaped-string` `limits.far-variable` `limits.long-line-at-the-end` |
| 125 / no verdict: the command line, the file, its size or the memory was not in order | status 125 | `example.reason-at-125` `start.tests-errors-125` `example.no-file-status-125` `start.file-of-n-gib-125` `start.cannot-map-memory-125` |
| `--work-gib N` says how many GiB of address space Doppio reserves, once for the file and once for its tables. | N GiB once for the file and once for the tables | `start.option-n-reserves` `limits.tables-sized-at-start` |
| It uses only what it touches. | only what is touched is used | `start.uses-only-what-it-touches` `limits.uses-what-it-touches` |
| Leave the option out at first: the value that Doppio then takes is right for nearly every file, Mathlib among them. | the usual value is right for nearly every file, Mathlib among them | `later.arena-nearly-every` `later.arena-mathlib` |
| No value of N makes a yes wrong; another one can only give an answer where there was none, or cost one. | no N makes a yes wrong; another N gives or costs an answer | `later.reader-checked` `page.statement-files-as-read` `limits.one-declaration-larger-n` `limits.too-many-expressions` `limits.another-n-gives-an-answer` `limits.n-never-turns-an-answer` |
| What happened / What another N does | the head of a table | none |
| status 125, and FILE is a large file / N has to be larger than the size of FILE in GiB. A file of N GiB or more is never checked in part | N larger than FILE in GiB; never checked in part | `limits.file-larger-than-n` `start.tests-sizes` `start.file-of-n-gib-125` |
| status 125, "cannot map memory" / the system did not grant the address space, a little more than 2 N GiB: take a smaller N, or lift the limit (`ulimit -v`) | a little more than 2 N GiB of address space; "cannot map memory" | `limits.address-space` `start.cannot-map-memory-125` |
| status 3 / a larger N can help, up to the largest that `checker/start/README.md` advises. For some files no N gives an answer | a larger N can help at status 3; for some files none does | `limits.one-declaration-larger-n` `limits.no-n-helps` `page.start-page-names-n` |
| Two kinds of values are to be avoided: with a very small N the tables do not fit, and no file gets a yes; with a very large one Doppio never empties its tables, needs much more memory, and a file that fills a table may get no claim. | a very small N: no yes (3, or 125 for a file that is not smaller than N); a very large one: never empties its tables, more memory, may give no claim | `limits.very-small-n` `limits.very-large-n` `limits.very-large-n-memory` `start.file-of-n-gib-125` |
| `checker/start/README.md` names the values, the usual one among them. | checker/start/README.md names the values | `page.start-page-names-n` `limits.values-of-the-start-page` |
| builds every proof from nothing, shows you the statement, with the SHA-256 of the file on your disk in it, and its axioms, and has con-leche and Doppio check the proof. | what check.sh does | `page.check-sh-does` `later.reader-checked` `page.paths` |
| It is a long build and wants a large machine: | a long build that wants a large machine | `later.long-build` |
| `VERIFY.md` says what each step shows and what it needs. | VERIFY.md says what each step shows and needs | `page.verify-says-each-step` `later.by-hand` |
| Four parts, each a Lean theorem of its own. | four parts, each a Lean theorem | `page.four-parts` `later.reader-checked` |
| 1. | a number | none |
| **The checker,** nearly all of the proof. | nearly all of the proof is the checker's | `page.mostly-the-checker` |
| Two routines, `cl_parse`, which reads the input, and `cl_fold`, which checks one declaration after the other, return on every path, touch only the memory they are given, and accept only if con-leche's checking function accepts the same input. | what the two routines do | `later.checker-statement` `page.names-of-the-two-routines` `page.statement-files-as-read` |
| 2. | a number | none |
| **The start of the process.** From the state that Linux leaves, the start code reads the command line, reads the file to its end, calls the two routines, and exits with their answer. | what the start code does | `page.four-parts` `later.reader-checked` `start.tests` `page.names-of-the-two-routines` |
| 3. | a number | none |
| **The bytes.** Parts 1 and 2 are about assembly programs; the bytes of the binary, decoded, are those programs. | the bytes decoded are the two programs | `page.four-parts` `later.reader-checked` |
| 4. | a number | none |
| **The model.** con-leche proves that what its checking function accepts has a model; this is carried over to the declarations of the file. | con-leche's model is carried over to the file's declarations | `page.four-parts` `others.conclusion-word-for-word` `later.reader-checked` `others.con-leche-proves-the-model` |
| Path / What | the head of a table | none |
| `Doppio/Headline.lean`, `Doppio/Headline/` / the theorem, the definitions it names, and the proof that joins the parts | what lies there | `page.paths` `page.layout` |
| `Doppio/Start/` / the description of the system calls, and the proof of the start of the process | what lies there | `page.paths` `page.layout` |
| `Doppio/Safe/`, `Doppio/Headline/Safe.lean`, `Doppio/Headline/Safety.lean` / one more theorem, `Doppio.safe`, with its statement and its proof; `check.sh` checks it too (`VERIFY.md`, "One more theorem") | what lies there; check.sh checks it too | `page.paths` `page.layout` `page.one-theorem` `page.verify-places` `later.reader-checked` |
| `Doppio/Bytes/` / the decoder, SHA-256, the bytes of the binary as Lean data, and the proof that they are the program | what lies there | `page.paths` `page.layout` |
| `ConLecheX86/`, `X86WP/`, `PROOFS.md` / the proof of the checker, its rules for reasoning about x86-64 code, and a guide to it | what lies there | `page.paths` `page.layout` |
| `ConLecheStatement/`, `ConLecheX86Text/`, `AsmRead/` / what the proof of the checker states, the assembly as a Lean object, and the reader that makes it | what lies there | `page.paths` `page.layout` |
| `text/` / the checker's built-in tables; assembly of earlier stages, whose lemmas the proof carries over where a function stayed the same | what lies there; earlier stages whose lemmas are carried over | `page.paths` `page.layout` `page.earlier-stages` |
| `checker/asm/`, `checker/start/` / the assembly: the checker, most of its files with one function each, and the start of the process | what lies there; most files with one function | `page.paths` `page.layout` `page.one-function-files` |
| `checker/bin/` / the binary | the binary | `page.paths` `page.sha-is-binary` |
| `kraken/` / the instruction semantics: a copy of a public commit of Kraken, unchanged, in a folder named after the commit | a copy of a public commit of Kraken, unchanged, the folder named after it | `page.kraken-folder` `others.kraken-tree` `others.kraken-commit` `others.kraken-model-of-x86` |
| `checker/build-start.sh`, `checker/maker/` / the script that assembles and links the binary again | the script makes the binary again | `page.paths` `page.made-again` |
| `check.sh`, `check.conf`, `VERIFY.md`, `tools/check-planted/` / the check, and the test of `check.sh` itself | the check and its test | `page.paths` `later.check-planted` |
| `LICENSE` / the licence of this work: the Apache License, Version 2.0 | the file LICENSE holds the licence of this work, the Apache License, Version 2.0 | `page.licence` `page.layout` `page.paths` |
| `THIRD-PARTY-NOTICES.md`, `LICENSES/` / what comes from other projects, and their licences | what comes from other projects, and the licences | `page.paths` `others.licences` |
| Doppio is licensed under the Apache License, Version 2.0; the file `LICENSE` holds its text. | the licence of this work is the Apache License, Version 2.0; its text is the file LICENSE | `page.licence` |
| Doppio stands on the work of others. | a heading in words | none |
| The proof of the checker is in part derived from the proofs of con-leche and of [con-ron](https://github.com/leanprover/con-ron), con-leche in Rust with its own proofs (both Apache License 2.0): in many places it restates their definitions and proofs, changed, for terms that lie in the program's memory. | in part derived from con-leche's and con-ron's proofs; Apache License 2.0; con-ron is con-leche in Rust with proofs | `others.notices-names-every-file` `others.licences` `others.con-ron-in-rust` `others.derived-in-part` |
| A few files hold text of [con-agua](https://github.com/leanprover/con-agua) (Apache License 2.0). con-leche's tables of built-in definitions are part of the assembly. con-leche itself, which Lake fetches, and the copy of Kraken (MIT) in `kraken/` are as their authors publish them; a few of our files hold parts of Kraken's text, some of it changed. | con-agua's text, con-leche's tables in the assembly, Kraken's text in our files; both unchanged | `others.notices-names-every-file` `others.licences` `others.con-leche-tables-in-assembly` `others.kraken-text-in-ours` `others.kraken-tree` `others.con-leche-unchanged` `others.derived-in-part` |
| `THIRD-PARTY-NOTICES.md` names every project and the files, as far as we found them. | THIRD-PARTY-NOTICES.md names every project and file | `others.notices-names-every-file` `page.paths` |

## The rows

| Row | What is looked at | What has to come |
|---|---|---|
| `page.one-sha` | one SHA-256 on the page, in the Lean line of the theorem | 1 in the line, 1 on the page |
| `page.sha-is-binary` | the page's SHA-256: the file's own, check.conf's, the Lean theorem's, that of the source's claim | one number |
| `page.lean-text` | the Lean text on the page is the text of the theorem and of the definition in the tree | word for word |
| `page.statement-files-as-read` | the files that the statement is read with are the ones that the page's words were written from | the stored sums |
| `page.names-in-files` | every Lean name that the page looks up in a file is declared in that file | 0 missing |
| `page.lines-two-three-without-checker` | the clause for every set theory names the parser's result and the model, and not the checking function | not named |
| `page.names-of-the-two-routines` | cl_parse and cl_fold are global functions of checker/asm/, and the start code calls both | 2 of 2 |
| `page.layout` | under every path of the layout lies what its row says | every row |
| `page.paths` | every path of this repository that the page names is in the tree | 0 missing |
| `page.one-theorem` | the second theorem stands in one row of the layout and nowhere else | 1 row |
| `page.messages-name` | the page says that the messages carry the old name if the binary's do, and only then | as the binary prints |
| `page.short-files` | the files that the page calls short are short | under 500 lines each |
| `page.four-parts` | each of the four parts of the proof is a theorem in the tree, and the top theorem is put together from them | 4 of 4 |
| `page.mostly-the-checker` | nearly all of the proof is the checker's | over 90 of 100 Lean lines |
| `page.one-function-files` | most files of checker/asm/ hold one function | over half |
| `page.earlier-stages` | text/ holds assembly of earlier stages that proof files import | 2 or more sets imported |
| `page.start-in-assembly` | checker/asm/ and checker/start/ hold assembly, and no source of another language makes a part of the binary | 0 others |
| `page.made-again` | checker/build-start.sh makes the binary again from checker/asm/ and checker/start/, twice, with no compiler | the same file, byte for byte |
| `page.kraken-folder` | one copy of Kraken, in a folder named after the commit that check.conf names | 1 folder |
| `page.con-leche-fetched` | con-leche is no part of the tree: Lake fetches it from its public address at a fixed commit | 1 package, git, the commit of check.conf |
| `page.start-page-names-n` | checker/start/README.md names the values of N, the usual one among them; it is the start code's own | the same number |
| `page.verify-says-each-step` | VERIFY.md has a row for every step of check.sh, and says what is needed | the steps of check.sh |
| `page.verify-places` | the places of VERIFY.md that the page points to are there | 2 of 2 |
| `page.check-sh-does` | check.sh holds the file's SHA-256, builds from nothing, prints statement and axioms, gives the export to con-leche and to the program | every step in the script |
| `page.check-sh-refuses-another-file` | check.sh on a tree whose binary is another file by one byte | ends with 1, FAILED at step 1 |
| `page.licence` | the licence of this work is the Apache License, Version 2.0: the page says so, and the file LICENSE holds that licence's unchanged text | the statement, the file as it was laid, no word of the text changed, no open mark |
| `example.page-blocks` | the page has the Lean text and the two command lines behind `An example.` | two blocks of 2 lines |
| `example.two-prints-verdict-0` | the page's first line, run as it stands | 0 |
| `example.hole-prints-verdict-2` | the page's second line, run as it stands | 2 |
| `example.hole-not-in-two` | the first line's file declares `two` and not `hole` | two, not hole |
| `example.export-holds-what-it-rests-on` | every constant that the file mentions is declared in it | none is missing |
| `example.misspelt-name` | a name that does not exist: leanexport prints an error and ends with 0, the file is nearly empty | 0 |
| `example.leanexport-comes-with-lean` | leanexport is a program of the toolchain; its format is lean4export's | lean4export |
| `example.export-numbers-in-order` | leanexport numbers names, levels, expressions one after the other | in order |
| `example.export-char-of-nat-before-string` | leanexport defines Char.ofNat before the first use of a string | before |
| `example.library-declares-sorry-ax` | the export of a whole module of Lean's library declares sorryAx, and nothing uses it | declared, unused |
| `example.ordinary-module-with-sorry-ax-accepted` | the export of a whole module that does not speak of sorryAx declares it all the same, unused, and is accepted | 0 |
| `example.pipe` | FILE is a pipe | 0 |
| `example.no-export-status-1` | a file that is no export | 1 |
| `example.no-file-status-125` | the command line or the file is not in order | 125 |
| `example.verdict-line` | what the standard output holds at the statuses 0 to 3 | 0 1 2 3 |
| `example.reason-at-125` | a reason is printed at 125, and no verdict | 125 |
| `example.same-as-con-leche` | each small file gets the same status from con-leche | the same |
| `example.none-that-con-leche-accepts-is-rejected` | no small file that con-leche accepts gets the status 1 | none |
| `example.sorry-anywhere-status-2` | a theorem with the proof `sorry`; `sorry` for one goal of two; a definition by `sorry`; `sorry` in the statement, the proof is whole; a whole proof about a definition by `sorry`; a proof with a `sorry` that it does not need | 2 |
| `example.own-axiom-status-2` | an axiom of one's own, a true one; an axiom of one's own: `False` | 2 |
| `example.propext-accepted` | a theorem by `propext` | 0 |
| `example.classical-choice-accepted` | a theorem by `Classical.choice` | 0 |
| `example.quot-sound-accepted` | a theorem by `Quot.sound` | 0 |
| `example.trust-compiler-accepted` | a theorem by `Lean.trustCompiler` | 0 |
| `example.of-reduce-bool-accepted` | a theorem by `Lean.ofReduceBool` | 0 |
| `example.of-reduce-nat-accepted` | a theorem by `Lean.ofReduceNat` | 0 |
| `example.native-decide-status-2` | a theorem by `native_decide` | 2 |
| `example.library-module-with-sorry-ax-accepted` | the whole module Init.Prelude of Lean's library | 0 |
| `example.unused-sorry-ax-any-type-accepted` | a whole module, `sorryAx` unused, with Lean's type; the same with the type `∀ p : Prop, p`; the same with the type `False`; the same with the type `Sort u` | 0 |
| `example.used-sorry-ax-status-2` | a whole module, `sorryAx` used, with Lean's type; the same with the type `∀ p : Prop, p`; the same with the type `False` | 2 |
| `example.undeclared-name-not-accepted` | an axiom that is used, its declaration taken out | not 0 |
| `example.very-large-power-status-1` | 2 ^ 5 % 2 = 0, the control; 2 ^ 16777217 % 2 = 0, one more than Lean's kernel computes | 1 |
| `example.string-accepted` | a theorem about a string, as leanexport writes it | 0 |
| `example.wrong-declaration-status-1` | a theorem with its own statement in the place of its proof | 1 |
| `example.format-version-not-looked-at` | an export with another version number of the format | 0 |
| `example.empty-line-status-1` | an export with an empty line | 1 |
| `example.small-theorem-accepted` | a small theorem | 0 |
| `limits.wrong-proof` | a theorem with a proof that does not prove it is rejected, with the right one accepted | 1 |
| `limits.small-file-at-once` | small files are answered at once (2 s of processor time) | 0 |
| `limits.long-number-inside` | a computation with numbers of 2,000 bits gets its yes, for each operation | 0 |
| `limits.long-number-declined` | many operations have a largest size, and beyond it the file is declined: five | 2 |
| `limits.power-inside` | a power with a small exponent gets its yes | 0 |
| `limits.power-too-large` | a power beyond what Lean's own kernel computes is rejected, by con-leche too | 1 |
| `limits.numbers-beyond-con-leche` | a power with a very large exponent, a left shift, a sum, a product and a successor beyond con-leche's longest number: rejected, by con-leche too | 1 |
| `limits.very-large-numbers-not-always` | why the page says `can be`: each of the five on such a number, where nothing asks for the number itself, is accepted, by con-leche too | 0 |
| `limits.operation-without-its-companions` | an operation without those that con-leche checks it against in the file is declined, by con-leche too; with them the file is accepted, by both | 2 |
| `limits.other-order` | entries in another order, and numbers with gaps, are read | 0 |
| `limits.other-spelling` | the fields of an entry the other way round are read | 0 |
| `limits.blanks` | blanks between the parts of a line are read | 0 |
| `limits.string-before-char-ofnat` | a string before Char.ofNat is declined; behind it, it is read | 2 |
| `limits.long-number-in-the-format` | a number of 20 digits where the format has a short one is declined | 2 |
| `limits.empty-line` | an empty line is rejected, by con-leche too | 1 |
| `limits.tables-inside` | files well inside every table get their yes | 0 |
| `limits.table-of-declarations` | more declarations than fit | 3 |
| `limits.table-of-terms` | more different terms than fit | 3 |
| `limits.table-of-names` | more names and texts than fit | 3 |
| `limits.one-declaration` | more terms in one declaration than fit | 3 |
| `limits.long-string` | a single string has a largest size: 2^32 - 1 letters | 3 |
| `limits.escaped-string` | a string with an escaped character has a smaller largest size | 3 |
| `limits.long-line-at-the-end` | a very long line gets 3 if fewer than four lines stand behind it, else its yes | 3 |
| `limits.too-many-expressions` | more expressions than can be numbered: declined; how many depends on N | 2 |
| `limits.one-declaration-memory` | one declaration that needs more memory than there is, with the usual N | 3 |
| `limits.one-declaration-larger-n` | the same declaration with a larger N | 0 |
| `limits.far-variable` | a variable too many binders away from where it is bound | 3 |
| `limits.no-n-helps` | a file that no N gives an answer | 3 |
| `limits.deep-inside` | steps inside one another, well inside the stack, with four values of N | 0 |
| `limits.too-deep` | more steps inside one another than the stack holds, which is as large with every N, from the least to the largest | 3 |
| `limits.kept-results` | a recursion that uses each result several times: with no result kept it would never end | 0 |
| `limits.no-answer-small-file` | small, correct files on which there is no answer when the run is stopped: twice the first count of steps that had none | no answer |
| `limits.no-answer-file-is-correct` | why the files without an answer are correct | 0 on a smaller one, by con-leche too; for two of the three Lean proves the statement for every size |
| `limits.doubling` | where the room for results ends, each step more takes at least twice the time, three times one after the other (each time the least of three runs) | 0, and three times running twice the time |
| `limits.late-yes` | a small file whose yes comes late | 0 after at least five times the time of a little smaller one |
| `limits.tables-sized-at-start` | the memory is reserved once, at the start: two pieces of N GiB, the same later | 0 |
| `limits.uses-what-it-touches` | with the largest N of the start page a small file takes less than 1 GiB | 0 |
| `limits.n-never-turns-an-answer` | at seven values of N the statuses of a file, but for 3 and 125, are the same: a right one, a wrong one, sorry, a string too early, a full table (not so where N is too small to number the expressions: 2, and 0 with the usual N, limits.too-many-expressions) | 0, 1 or 2, one of them for a file, and else 3 or 125 |
| `limits.very-small-n` | with a very small N no file gets a yes; with the least useful one it does | 3 or another status, never 0 |
| `limits.very-large-n` | with a very large N the tables are never emptied, and a file that fills one gets no claim | 3 |
| `limits.very-large-n-memory` | with a very large N a run takes much more memory: at least twice as much | 0 |
| `limits.another-n-gives-an-answer` | 4,000,000 theorems: no answer with the usual N, one with a very large N | 0 |
| `limits.values-of-the-start-page` | the values of N that checker/start/README.md names are those of the binary | 0 at its values, 3 below them |
| `limits.file-larger-than-n` | a file of N GiB is not checked, not in part either; with a larger N it is | 125 |
| `limits.address-space` | a little more than 2 N GiB of address space; a smaller N or a higher limit helps | 125 |
| `limits.no-false-rejection` | no small file that con-leche accepts is rejected; what both reject | 1 where con-leche rejects, never where it accepts |
| `limits.all-kinds` | one file beyond each kind of limit, and what happens there | 2, 1, 3 or no answer, as it says |
| `others.con-leche-commit` | the commit of con-leche: Lake's two files, check.conf and the notices name one and the same, and it is on a branch of the public repository | one commit |
| `others.con-leche-unchanged` | Lake fetches con-leche as it is: no patch, no override, no module of con-leche and no copy of one in the tree | none |
| `others.kraken-commit` | the folder in kraken/ is named after the commit that the notices name, and is the one that Lake and check.conf use | one commit |
| `others.kraken-tree` | git's tree id, worked out from the files in kraken/, is that of Kraken's commit | the same id |
| `others.kraken-model-of-x86` | Kraken is a Lean model of x86-64 | Kraken's own words, and its Lean files |
| `others.lean-program-with-proof` | con-leche is a proof checker in Lean with a Lean proof that what it accepts has a model, and so no contradiction | its program and its two theorems |
| `others.conclusion-word-for-word` | line 2 of the theorem is the conclusion of con-leche's main theorem | the same words |
| `others.line-three-in-its-terms` | line 3 is ours, and every word of it is con-leche's | its four definitions |
| `others.con-leche-paths` | every path of con-leche that the README names is in con-leche, and holds what the README says: the parser, the definition of a model, the set theory | parseChunks, IsModel, SetTheory, each in its place |
| `others.model-in-words` | what a model is: a member of its type, a definition is its value, a recursor computes by its rules | three clauses |
| `others.constants-of` | the constants that lines 2 and 3 speak of: all but sorryAx | one empty case, sorryAx |
| `others.model-is-false-empty` | in a model False is the empty set, so no constant has the type False | two theorems |
| `others.built-in-definitions` | con-leche's checking function gets the file's list with con-leche's own built-in definitions | its prelude, in Soundness |
| `others.plain-and-faster-form` | the theorem names con-leche's plain checking function, which keeps no results; con-leche's program runs a form that keeps them, for performance in its own words, with theorems of its own | two functions, its words for each, and the theorems |
| `others.con-leche-proves-the-model` | con-leche proves that what its checking function accepts has a model | its theorem |
| `others.accepted-axioms` | the axioms that con-leche accepts: propext, Classical.choice, Quot.sound and three about compiled code that the pinned Lean no longer has | these six |
| `others.sorry-ax-allowed-unused` | sorryAx may be declared, with any type, and every use of it is refused; Lean's library declares it | declared: yes, used: no |
| `others.undeclared-names-refused` | con-leche's checking function refuses a name that is not declared | refused |
| `others.set-theory` | con-leche's set theory: Zermelo-Fraenkel with an endless chain of universes | its fields, no other |
| `others.con-leche-needs-it-too` | con-leche's own main theorem assumes the same set theory | the same premise |
| `others.parser-machine-word` | con-leche's parser counts bytes with a machine word | USize |
| `others.sixty-four-bit-premise` | the theorem has one premise, h64, and it is true of the pinned Lean | 64 |
| `others.con-leche-compares` | con-leche can compare a file with a statement of yours | its option and its theorem |
| `others.large-power-rejected` | con-leche rejects a power with a very large exponent, and a left shift, a sum, a product or a successor whose result is longer than its maximum: `the kernel refused a `Nat` numeral because its size exceeds the maximum`, --max-nat-size, with the default of its help | status 1 for each of the five |
| `others.empty-line-rejected` | con-leche rejects an empty line | status 1 |
| `others.leanexport-comes-with-lean` | leanexport comes with Lean, and writes the format of lean4export | a file of the toolchain |
| `others.export-order` | leanexport numbers names, levels and expressions one after the other and defines Char.ofNat before the first string | no gap, and before |
| `others.licences` | con-leche, con-ron, con-agua, Batteries and Lean: Apache License 2.0; Kraken: MIT; LICENSES/ holds their files and no other | the same bytes, for every file of LICENSES/ |
| `others.con-ron-in-rust` | con-ron is con-leche in Rust with its own proofs | its own words, Rust and Lean files |
| `others.notices-names-every-file` | the files whose head names another project are those that the notices list | no difference |
| `others.derived-in-part` | many files of the proof restate definitions and proofs of con-leche and con-ron; a few hold text of con-agua | a long run of the same words in many files, in a few for con-agua, and seldom by chance |
| `others.kraken-text-in-ours` | a few of our files hold parts of Kraken's text, some of it changed | its text |
| `others.con-leche-tables-in-assembly` | con-leche's tables of built-in definitions are part of the assembly | the same bytes |
| `start.segments` | no loaded part of the program file may be both written and executed | none |
| `start.a-write-to-code-ends-a-process` | a store into code that is mapped as this file asks for its own ends the process | ended by signal 11 |
| `start.a-forbidden-access-ends-a-process` | a load where nothing is mapped, and a store into data mapped as this file asks for its own, end the process | ended by signal 11 |
| `start.six-calls` | the system calls of the program are the six that the page names | 6, the same |
| `start.one-thread` | no call of the program makes a thread or a process; a run has one thread | 1 |
| `start.private-memory` | all memory of the program is private to it | private |
| `start.no-handlers-flag-off` | Linux starts the program without signal handlers, the alignment-check flag off | none, off |
| `start.state-at-start` | each condition of `Entry` (Doppio/Headline/Process.lean) holds before the first instruction | each holds |
| `start.static` | x86-64, no interpreter, no shared library | none |
| `start.tests` | checker/start-tests: every group, against the Linux of this machine | all: PASS |
| `start.refusing-calls-does-no-harm` | a tracer refuses one call: the right answer or 125, never a wrong yes | the answer or 125 |
| `start.a-tracer-can-write-into-it` | a tracer changes the input in the program's memory after the last read: a rejected file gets another answer | another answer |
| `start.a-tracer-can-lie-about-memory` | a tracer answers the request for new memory with the address of the input: the program believes it, writes over its input, and an accepted file gets another answer | another answer |
| `start.arguments-fill-the-stack` | arguments nearly fill the stack: Linux can end the process at its first store there; that is no yes | no answer or 125 |
| `start.waits-on-a-pipe` | it waits on a pipe that nobody writes to, and on a terminal | no answer |
| `start.signal-ends-it` | a signal from outside ends it, without an answer | no answer |
| `start.no-memory-ends-it` | Linux ends it for lack of memory, without an answer | no answer |
| `start.sigpipe` | its own write ends it when nobody reads its output | no answer |
| `start.option-n-reserves` | N GiB of address space for the file, N GiB for the tables | 2 N GiB |
| `start.uses-only-what-it-touches` | of that address space only what is touched is resident | a small part |
| `start.file-of-n-gib-125` | a file of N GiB or more is never checked in part | 125 |
| `start.cannot-map-memory-125` | an address space that is too small: 125, `cannot map memory`; a smaller N helps | 125 |
| `start.tests-answers` | every test file of con-leche: the program has read exactly the bytes of the file | every case of answers |
| `start.tests-pipe` | pipes, whole and in pieces: the answer is the one for a file with the same bytes | every case of kinds,short |
| `start.tests-replace` | FILE is changed while the program reads: the answer is about the bytes that it read | every case of replace |
| `start.tests-errors-125` | a call fails or memory is lacking: 125; failed advice or printing changes no answer | every case of errors |
| `start.tests-filter` | a filter answers the first read with 0: a rejected file is then accepted, as empty | every case of filter |
| `start.tests-entry` | the state at the start, for names and environments of many lengths | every case of entry |
| `start.tests-cmdline` | generated command lines: the status, the reason printed, the file that is opened | every case of cmdline |
| `start.tests-sizes` | FILE as large as N GiB or larger: 125; otherwise it is read to its end | every case of sizes |
| `later.reader-checked` | check.sh, from nothing, in a fresh clone: the last line | CHECKED for both theorems, three axioms, accepted by con-leche and by the program |
| `later.own-proof` | the export of the proof itself | accepted by con-leche and by the program |
| `later.statements-pinned` | the statement of the theorem, every definition below it, and the theorems it rests on, beside the stored ones | the same, for this binary |
| `later.long-build` | the build from nothing: minutes, and the most memory at one time | 10 minutes or more on that machine, 16 GiB or more |
| `later.checker-statement` | the theorem on the two calls: its axioms, its statement beside the stored one, the kernel once more on every module | PASS each |
| `later.forms` | checker/forms/test.sh on this binary | forms: PASS |
| `later.check-planted` | tools/check-planted/planted.py: the test of check.sh | planted: n of n as required |
| `later.by-hand` | the commands of VERIFY.md, run by hand in the built tree | HAND: PASS, all of them |
| `later.arena-no-wrong` | the arena's rows of this binary: the word `incorrect`, a status that is not the right answer | 0 wrong answers |
| `later.arena-mathlib` | the arena's row for Mathlib, with the value of N that the program takes itself | accepted |
| `later.arena-nearly-every` | the arena's tests whose right answer is yes | over 97 of 100 get it, with the usual N |
| `later.arena-no-false-rejection` | the arena's tests whose right answer is yes | 0 rejected |
