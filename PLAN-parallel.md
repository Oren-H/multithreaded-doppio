# Plan: parallel Doppio (range workers + verified recombination)

Status: carried out up to the theorem about the binary (stage 4); open are a review of the contract of the new system
calls, the check by further checkers, and CI. It began as a plan, written from reading the repo and con-leche (commit
e3f386a), with timings measured on the unmodified checker. The table below and section 5 say what was built and what Lean
has checked; elsewhere, where the text still says what was planned, it says so.

**Decided:** workers skip proofs, definition bodies *and* statement checks before their range (decision 3).
One program parses the file and forks its workers (decision 1, now option B). The program comes first, the proofs
after it. The goal was a proof about the bytes of the binary (stage 4), and is reached.

**Progress. `doppio-par` is verified in Lean** (`doppio_par_sound`, 2026-12-29), as the file with the SHA-256
`3af8d781225aa0dab7e2d8a29b490901afe7207aa6539c16a052421c7e8e7b12`, given the contract of step 6a, which awaits a review.

| Step | State |
|---|---|
| 0 to 2: measure, worker, the program that forks | built and tested: `checker/par/bin/doppio-par`, see `checker/par/README.md`. It replaces the Python launcher and splitter, which are removed |
| 3: recombination theorem | **proved**, checked by Lean: `recombine`, `recombine_ranges`, `recombine_loop`, `recombine_loopJ` in `par/DoppioPar/Recombine.lean`; axioms `propext`, `Classical.choice`, `Quot.sound` |
| 6a: contract of the three new system calls, the model with children, the statement `SoundnessPar` | **a draft**, compiled by Lean, taken for granted by the theorem and not reviewed: `par/DoppioParOs/Contract.lean`. Definitions and small theorems about the contract itself; nothing about the program |
| 4: the working model with a range | **proved**, checked by Lean, same three axioms: `workerFold_claim`, `accOwnB_of_ranges` in `par/DoppioParModel/Worker.lean`. About the model only: that the assembly does what this model says is step 5 |
| 5: assembly | **proved**, checked by Lean, same three axioms: an exit 0 of `rg_cl_fold` with a range is the worker's claim, later tries included, at the release's own parts (`cl_fold_claim_closed` in `par/DoppioParAsm/Closed/Whole.lean`). It speaks of one call of that routine; that the start code makes such calls is step 6 |
| 6b: start code | **proved under hypotheses**, checked by Lean, same three axioms: from the kernel's entry every run of the parent comes to its exit, with 0 only for an accepted file (`start_ends` in `par/DoppioParStart/Whole.lean`). The hypotheses are what the three routines do that it calls, which step 6c proves, and the contract of the system calls, which stays taken for granted |
| 6c: bytes | **proved**, checked by Lean, same three axioms: `doppio_par_sound` in `par/DoppioParTheorem/Headline.lean`, `SoundnessPar` of the bytes of `doppio-par`. It joins `binaryLayer` (the file holds the texts, `checker/par/layer.sh`), `text_closed` and `routines_do` (the theorems of step 5 and of the release) by `LayerPar.soundness_of` |

The code differs from step 1 below in three ways: one header slot (offset 2560) instead of two; the skip is a jump from
`rg_decl_kind.s` straight to the install routines, so `decl_arms.s` is unchanged; and no routine of the release is
replaced: the changed ones are copies with their own names (`rg_...`) behind the release's text (step 5).

The former launcher gave a wrong yes in a test: started with standard input or output closed, it read an empty input. It
was fixed, but it was trusted code, and no planned proof would have caught such a mistake. This is why it is gone.

## 1. The architecture in plain language

- Today Doppio checks declarations one after another. Each is checked, then installed into the environment
  so later ones can use it.
- For a theorem or a definition that has three parts: check the statement, check the proof or body, and
  record it in the environment. Only the record is needed to *use* the declaration later.
- A **worker** is Doppio given a range `[LO, HI)` of declaration positions. Before `LO` it only records
  theorems, ordinary definitions and opaques; inside the range it does the full check; it stops at `HI`.
  Inductive types, axioms, quotients and the special built-in definitions always get the full treatment.
- The **parent** reads and parses the file, forks N workers with ranges that tile `0..∞`, and answers yes only if
  every worker says yes.
- The parent also picks the cut points so the chunks take about equal time. This affects speed only, never
  correctness.
- Why this is sound: each worker's yes means "assuming everything before position k is fine, declaration k
  is fine" for every k in its range. If every position belongs to some worker, a short induction turns
  that into "the whole file is fine". That induction is the **recombination theorem**.
- A worker never has to trust the unchecked prefix. If the prefix is wrong, the worker that owns the wrong
  declaration says no.
- With one job, or a small file, nothing is forked, and the program is meant to behave exactly as today's Doppio.

```
                 file.ndjson
                      |
        parent: read, parse, choose cut points 0 < c1 < c2 < c3 (speed only)
                      |  fork
      +---------------+---------------+---------------+
   child 0         child 1         child 2         child 3
   [0,c1)          [c1,c2)         [c2,c3)         [c3,2^64-1)
   check 0..c1     install 0..c1   install 0..c2   install 0..c3
                   check c1..c2    check c2..c3    check c3..end
      |               |               |               |
      +--- parent waits in this order: the first status that is not 0, else 0
```

## 2. Findings in the code that make this workable

**Check and install are interleaved, but the expensive part is one call.**
- `drv_fold` loops over an order array and calls `decl_step` per record (`checker/asm/drv_fold.s:9-27`).
  The count is read once from `1200(%r14)` (line 9).
- `decl_step` calls `decl_gate`, `basis_names_ok`, `env_facts_ok` (`decl_step.s:10-18`). `decl_gate` wraps
  `decl_kind` with the `String` gate (`decl_gate.s:58-85`). `decl_kind` dispatches on the record's kind
  byte (`decl_kind.s:6-22`).
- The three value-carrying arms (def, thm, opaque) each call `value_check` exactly once
  (`decl_arms.s:137, 210, 254`). `value_check` (`decl_arms.s:5-77`) is infer-the-value plus
  defeq-with-the-type. Nothing else calls it.
- The install (`env_install_cv.s`) copies fields of the record and needs no result of the value check.
- Inductive blocks, axioms, quot and the Nat/byte/String certificates set state that later checks rely on.
  The plan leaves all of those untouched and always executed.

**The retry path is compatible.** `cl_mark` snapshots the 4096-byte header before the fold and
`cap_restart` copies it back (`cap_again.s`). A range stored in the header before `cl_mark` survives a
retry.

**con-leche already has the recombination ingredients.**
- `checkDecl_pushes`: an accepted pure step's result is `env.pushDelta (declConstants d) (declTables d)`,
  a function of the record alone (`ConLeche/Verify/Cached/PureRun.lean:394-397`).
- `declConstants`, `declTables`, `streamEnv`: `ConLeche/Kernel/Install.lean:79-104`.
- `PureRun.append`, `PureRun.env`, `PureRun.of_foldlM`: same `PureRun.lean`, lines 520-548.
- `checkDecls_of_jobs`, `checkDecls_of_jobs_from` (`ConLeche/Verify/Cached/StreamIndex.lean:526, 543`) are
  the same idea for con-leche's cached checker and the model for our theorem. Not used directly, because
  Doppio's statement is about the pure fold.

**Doppio's model is already abstract enough.**
- The fold model is parametric (`ConLecheX86/M4a/Top.lean:41-66, 100-105`).
- `fold_pureRun` proves "accepted fold from any state with the invariant gives a `PureRun`"
  (`M4a/TopLink.lean:91-113`).
- `thmM_link` (`M4a/ArmLinks.lean:274-307`) ends in `installH_finish` (lines 46-55), which needs only
  con-leche's pure accept, not how it was obtained. So a skipped value check can be replaced by a
  hypothesis that con-leche accepts the record.
- `CallIn` leaves `rdx` and `rcx` unnamed (`ConLecheStatement/TwoCalls.lean`), so they are free to carry
  `LO` and `HI` into `cl_fold`.
- The header has spare zero cells (`gapOffs`, `ConLecheX86/F2/Prove/F9/ClCheck.lean:23`) with a precedent
  for carving one out (`F2/Walk/Parse.lean:76-88`).

**Measured.** A scratch copy of the checker with time stamps between the steps, on exports of three libraries
that ship with Lean 4.37.0 (one run each, 2.1 GHz cloud machine). All were accepted.

| | Init | Std | Lean |
|---|---|---|---|
| Declarations | 61,002 | 100,375 | 175,734 |
| Read + parse | 0.62 s | 0.87 s | 1.17 s |
| Fold | 2.10 s | 3.30 s | 4.02 s |
| Fold: theorem proofs | 80.0% | 77.1% | 68.1% |
| Fold: definition bodies | 7.0% | 8.1% | 15.9% |
| Fold: statement checks | 7.2% | 9.5% | 9.3% |
| Fold: inductive types | 3.0% | 2.9% | 4.1% |
| Fold: record in the environment | 0.2% | 0.3% | 0.3% |

Ideal speedup for `Lean`, computed from the time of each declaration, for contiguous ranges:

| Skipped before the range | Registering all | 4 workers | 8 workers | Limit |
|---|---|---|---|---|
| Theorem proofs | 1.28 s | 1.8x | 2.0x | 2.1x |
| Proofs and bodies | 0.64 s | 2.1x | 2.5x | 2.9x |
| **Proofs, bodies and statement checks (chosen)** | 0.25 s | 2.3x | 2.8x | 3.6x |

These assume perfect balance, no slowdown from workers sharing the memory bus, and that skipping a step does
not make a later one slower. Parsing, about a fifth of the total, is the main limit. Mathlib is not measured.

## 3. Decisions

### Decision 1: process model

| | A. Separate worker processes + launcher | B. Fork inside one verified process |
|---|---|---|
| What runs | N copies of `doppio FILE --range LO HI`, started by a small script | One process parses, then forks children that each check a chunk; parent waits |
| Changes to the trusted OS model | None: six syscalls, one process | Adds `fork`/`clone`, `wait4` to `Doppio/Start/Os.lean` and a multi-process `step` |
| What is proved | Per process: exit 0 ⇒ range claim. Pure Lean: tiling claims ⇒ whole file accepted | One theorem about one run of one binary |
| Trusted in addition to today | The launcher starts ranges that tile, gives all workers the same bytes, reports 0 only if all are 0 | The new syscall contract |
| Cost | Each worker parses again (N× parse CPU and memory, but at the same time, so about the same waiting time) | Parse once; memory shared copy-on-write (partially) |
| Proof cost beyond the worker | Small: a new argument in the start code | Large: new process semantics, new start-code proof |

**Decided: B.** The prototype was built with A. It showed where A is weak: the launcher stays trusted, with Python, even
when every step is done, and it did contain a mistake that gave a wrong yes. With B one theorem speaks of one run of
one binary; what is trusted in addition is what three system calls do.

**The reason is trust, not memory.** Measured on the export of `Lean` with 4 workers, with a throwaway program in C that
calls `cl_parse` and `cl_fold`; the memory of all processes together when the workers are done:

| | Huge pages | Without huge pages (about 30% slower) |
|---|---|---|
| Separate processes, each parses | 7.2 GB | 5.5 GB |
| Fork after the parse | 6.5 GB | 4.9 GB |

Right after the parse 0.65 GB is in use. Most of the memory is what each worker writes while it checks, so forking
cannot save much. The finished program: 5.9 GiB at most, the launcher with 4 workers 6.8 GiB; both 2.4 s, against 4.2 s
and 2.7 GiB for `doppio`.

**How the program is made so that it can be proved** (`checker/par/start/_start.s`):

- *Coverage is a loop invariant.* The ranges are made from the last to the first; after each fork `HI := LO`. The loop
  starts with HI = 2^64-1 and ends after the range with LO = 0. `recombine_loop` is stated in this form, for any choice of
  the cut points.
- *The choice of the cut points needs no knowledge of the parse.* The two-call statement says nothing about what
  `cl_parse` leaves in the work region (`P` is opaque). So this code checks every address against the work region before it
  reads, only reads, and ends for whatever bytes it finds.
- *The pids are kept in the memory of the input*, which `cl_fold` does not need any more and which the statement allows to
  hold anything (`callPreFold` has no input cells). The work region is left exactly as `cl_parse` returned it.
- *Three new system calls*: `clone(0, 0)`, `wait4(pid, status, __WALL, 0)` and, in the child, `prctl(PR_SET_PDEATHSIG,
  SIGKILL)`. No signal handler, no thread, no shared memory.

A variant worth knowing: the parent walks the declarations in install-only mode and forks a child at each
chunk boundary. This saves processor time and memory, not much waiting time; and coverage becomes a loop
invariant of the walk itself.

### Decision 2: how far verification goes (stages)

| Stage | Delivers | Lean theorem | Tested only | Trusted |
|---|---|---|---|---|
| 1 | Prototype program that forks, recombination theorem | `recombine` (pure, depends only on con-leche) | That workers satisfy the range claim; verdict equality with sequential Doppio | The whole program |
| 2 | Model-level proof | The working model with skip satisfies the range claim | That the assembly implements that model | Assembly-to-model for changed functions, start code |
| 3 | Assembly-level proof | `cl_fold` with a range meets the two-call statement with the range claim | — | Start code, bytes |
| 4 | Binary-level proof | `SoundnessPar` about the bytes of `doppio-par`, runs with children included | — | What `doppio` trusts, and the contract of `clone`, `wait4` and `prctl` |

The target is stage 4. The stages are the order of work, not a menu: each rests on the one before it. The
prototype comes first because the proofs are tied to the exact code. Stages 3 and 4 need a large build machine.

### Decision 3: what a worker skips before its range (decided)

All three: **theorem proofs, definition/opaque bodies, and statement checks**. The worker that owns the
declaration does them. The worker's claim about position k already assumes that everything before k is accepted.

**Found in step 4: con-leche's acceptance alone is not enough as this assumption.** Doppio relies on a little more than
con-leche checks: that `Char.ofNat` is declared before the first constant with a string literal in it. Doppio declines a
file that breaks this, con-leche does not ask for it. Behind such a constant, only written down, the invariant of
Doppio's state does not hold, so this proof cannot say what the worker's later answers mean. (No file with a wrong answer
is known; the proof does not go through, that is all.) The way out needs no change to the program: the worker that owns
that constant declines it. So a worker's yes may say more, that the environment behind each record has the property
(`StoredResT`), and every worker may assume it of the records before its range: `WorkerClaimJ`, section 4.1.

Never skipped, because later checks rely on what they establish: inductive blocks, axioms, quotients, the
`String` gate, and definitions and opaques with a special name (certified `Nat` and byte operations,
`Nat.div`/`Nat.mod`, `String.ofList`/`Char.ofNat`, `Lean.reduceBool`/`Lean.reduceNat`).

Cost for the proof: for a skipped declaration every fact that the arm link now takes from the two checks (the
type is a type, the constants resolve, the name is new) has to come from the hypothesis that con-leche accepts
the prefix.

### Decision 4: the choice of the cut points

- **Static contiguous ranges, chosen by the parent** (built). A declaration's place is the number of its proof or body
  among the expressions, which grows along the list. The parent cuts where this number passes a share of the total;
  later ranges get less, because a worker also spends about a tenth of the time on what comes before its range.
  Nothing about the choice has to be proved, except that the code ends and only reads.
- **Oversplit + pool**: more parts than cores. Balances better, pays the install-only prefix per part.
- **Dynamic work-stealing with shared memory**: needs a concurrency proof. Not recommended.

Only coverage must be verified: every position is in some worker's range. With ranges `[c_i, c_{i+1})`,
`c_0 = 0`, last `HI = 2^64-1`, that holds for any numbers in between, also when they are not in ascending order. An inductive block is one record,
so it is never cut.

### Decision 5: the parse stays in one process (for now)

The question was whether each worker could build only the expressions that its own range needs, instead of one process
building all of them before the first fork. **Not now: the gain is small, and the parser would need a new proof.**

Measured on exports of the libraries of Lean 4.37.0, on the same kind of machine as in section 2, with throwaway programs
that are not in this repository.

*Little is built twice.* A worker needs the statements and proofs of its own range and, recursively, the statements and
definition bodies (not the proofs) of what these use. In % of all expressions of the file:

| Workers | All workers together | The worker with the most |
|---|---|---|
| 2 | 104 to 106 | 54 to 56 |
| 4 | 110 to 112 | 29 to 30 |
| 8 | 117 to 125 | 16 to 20 |
| 16 | 126 to 143 | 9 to 14 |

*Most of the parse is building.* `Lean`: reading the file takes 0.23 s, `cl_parse` 0.92 s. By sampling, 61 to 69% of
`cl_parse` builds expressions (looks for an equal one, adds a new one), the rest scans text. The fast paths of `ps_lines`
do both at once, hence the range. `Init` is alike.

*But finding what a worker needs costs most of what is saved.* References point backwards, so one pass from the end of the
text to its start can mark it. With 4 workers at once on `Lean`:

| | Now | Built per worker |
|---|---|---|
| Read | 0.23 s | 0.23 s |
| Find what is needed | - | 0.49 s, measured; a prototype in C++, not tuned |
| Parse | 0.92 s | 0.28 s, estimated: 30% of 0.92 s |
| Sum | 1.15 s | 1.0 s |

So about 0.15 s of a run of 2.4 s, and at most 0.6 s if finding were free (locating the line ends alone takes 0.05 s).

What it would need for a proof: every line of the file has a worker that validates it, used or not, because con-leche
rejects a file with a malformed line; a worker that meets something it did not load gives up and never takes it for absent.

Loading only what some *theorem* uses is not an alternative. It keeps 88 to 98% of the expressions, and it would accept a
file with a wrong definition that no theorem uses, which con-leche rejects.

Worth another look with more workers, or when Mathlib is measured.

## 4. The Lean statements

### 4.1 Recombination (pure; stage 1): proved

In `par/DoppioPar/Recombine.lean`, with more than here: `recombine_loop`, for ranges as the program makes them, and the
form that the workers need, with a property `J` of the environments (decision 3). The conclusion is the same and does not
mention `J`; it only has to hold of the empty environment.

```lean
/-- The records before position `k`: con-leche accepts them, and every environment on the way has the property. -/
structure PrefixOk (pins) (J : Env → Prop) (ds) (k : Nat) : Prop where
  run : PureRun pins (ds.take k) Env.empty (envAt ds k)
  envs : ∀ i, i ≤ k → J (envAt ds i)

def WorkerClaimJ (pins) (J : Env → Prop) (ds) (own : Nat → Prop) : Prop :=
  ∀ k (hk : k < ds.length), own k → PrefixOk pins J ds k →
    ∃ E', checkDecl .verified (pureOps .verified) pins (envAt ds k) ds[k] = .ok E' ∧ J E'
```

The form without a property, which was planned first:

```lean
import ConLeche.Verify.Cached.PureRun
open ConLeche

namespace Doppio.Par

/-- The environment the records before position `k` denote. -/
abbrev envAt (ds : List Declaration) (k : Nat) : Env := streamEnv (ds.take k)

/-- What one worker's yes says: for every position it owns, IF con-leche accepts everything
before it, THEN con-leche accepts the record there. -/
def WorkerClaim (pins : List NatOpPinSet) (ds : List Declaration) (own : Nat → Prop) : Prop :=
  ∀ k (hk : k < ds.length), own k →
    PureRun pins (ds.take k) Env.empty (envAt ds k) →
    ∃ E', checkDecl .verified (pureOps .verified) pins (envAt ds k) ds[k] = .ok E'

/-- Every position owned by some worker, every worker's claim: the pure fold accepts. -/
theorem recombine {pins : List NatOpPinSet} {ds : List Declaration} {ι : Type}
    (own : ι → Nat → Prop)
    (cover : ∀ k, k < ds.length → ∃ w, own w k)
    (claims : ∀ w, WorkerClaim pins ds (own w)) :
    checkDeclsPure .verified (pureOps .verified) pins ds = .ok (streamEnv ds)

/-- The form for ranges that tile. -/
theorem recombine_ranges {pins ds} (cuts : List Nat)   -- c₀ = 0, …, last ≥ ds.length
    (h0 : cuts.head? = some 0) (hlast : ∃ c, cuts.getLast? = some c ∧ ds.length ≤ c)
    (claims : ∀ i, i + 1 < cuts.length →
      WorkerClaim pins ds (fun k => cuts[i]! ≤ k ∧ k < cuts[i+1]!)) :
    checkDeclsPure .verified (pureOps .verified) pins ds = .ok (streamEnv ds)
```

Proof sketch: show `PureRun pins (ds.take k) Env.empty (envAt ds k)` for all `k ≤ ds.length` by
induction; the step takes the worker from `cover`, applies its claim, rewrites with `checkDecl_pushes`,
appends with `PureRun.append`.

### 4.2 The worker's contract (stages 2-3)

**Proved for the model** (`par/DoppioParModel/`):

| File | What |
|---|---|
| `Range.lean` | `RangeFold`, the release's fold with flushes in which the records before `lo` go through another function, and `rangeFold_claim`: its end is the worker's claim. Over any parts of the model |
| `Record.lean` | `recordM`, that function: the model of `rg_decl_kind__before`. `recordM_link`: where con-leche accepts the record, the install alone leaves the state that the full check would have left |
| `Worker.lean` | both at the model that the proof of the binary reads (`theCheckerM3RAtU5R`): `workerFold_claim`, `accOwnB_of_ranges` |

```lean
def RangeClaim (preB b pb : ByteArray) (lo hi : Nat) : Prop :=
  PinsNoStr (pinsOfBuf pb) → ∃ r1 r, Frontend.parseChunks [preB] = .ok r1 ∧ Frontend.parseChunks [b] = .ok r ∧
    WorkerClaimJ (pinsOfBuf pb) StoredResT (Frontend.preparePrelude ⟨r1.decls⟩ r.decls).toList
      (fun k => lo ≤ k ∧ k < hi)

theorem workerFold_claim … (h : WorkerFold M O L init F b pb lo hi) : RangeClaim preB b pb lo hi

theorem accOwnB_of_ranges (n : Nat) (lo : Nat → Nat) (h0 : lo 0 = 0) (hlen : …)
    (h : ∀ i, i ≤ n → RangeClaim preB b pb (lo i) (if i = n then 2 ^ 64 - 1 else lo (i + 1))) : AccOwnB preB b pb
```

`AccOwnB` is what the release's own fold gives for one process. What the two theorems still ask for, beyond what the
release's proof already supplies: `hlen`, that the list has at most 2^64-1 records, and `WorkerFold` itself, that is, that
a yes of `cl_fold` comes from such a fold (step 5).

**For the assembly** the theorem is `cl_fold_claim_closed` (step 5), with `RangeClaim` as its conclusion. It took the place of
the following, which was planned first, at con-leche's own prelude and pins; the names that it defines are not in the Lean files:

```lean
def RangeAcceptsOwn (b : ByteArray) (lo hi : Nat) : Prop :=
  ∃ pre r, Frontend.builtinPreludeE = .ok pre ∧ Frontend.parseChunks [b] = .ok r ∧
    Doppio.Par.WorkerClaimJ natOpPinSets StoredResT (Frontend.preparePrelude pre r.decls).toList
      (fun k => lo ≤ k ∧ k < hi)

structure CallArgsR extends CallArgs where
  lo : Nat
  hi : Nat

def CallInR (a : CallArgsR) (t : MachineData) : Prop :=
  CallIn a.toCallArgs t ∧ t.regs.rdx.toNat = a.lo ∧ t.regs.rcx.toNat = a.hi

def ClaimRange (a : CallArgsR) (c : BitVec 64) : Prop :=
  c = ACCEPT → RangeAcceptsOwn a.b a.lo a.hi

theorem version38_two_step_range : TwoStepRangeStatementWith ClaimRange V38.code V38.rodata

theorem claimAcc_of_range {a : CallArgsR} (hlo : a.lo = 0) (hhi : a.hi = 2^64 - 1) {c} :
    ClaimRange a c → ClaimAcc a.toCallArgs c
```

### 4.3 The headline for the parallel checker (stage 4)

The contract and the statement are in `par/DoppioParOs/Contract.lean`; the contract is a draft whose review is open. The model has
two levels:

- **A child** is a single process: the present `step` (`Doppio/Headline/Process.lean`) and one call more, `prctl`
  (`childStep`).
- **The parent** has its own process and a list of children that it has not waited for, each with its pid and the state in
  which it started (`Par`, `parStep`): `step`, `clone` and `wait4`.

What `wait4` tells about a child that ended by itself is a status `s` with

```lean
def ReportedStatus (f : File) (p : Proc) (s : Nat) : Prop :=
  s < 256 ∧ ∀ Q : Nat → Prop, Eventually (childStep f) (fun q => ∃ s, Exits f q s ∧ Q s) p → Q s
```

so what is proved of every run of the child holds of the reported number. `Q` ranges over properties of the number, not
of the child's states: the latter would promise things that Linux does not, and a contract that promises too much
proves anything. `reportedStatus_exists` proves that the clause leaves a status whenever every run of the child ends.
The contract admits a failed `clone`, a failed `wait4` and a child that a signal ends.

The statement is `SoundnessPar`: `Doppio.Soundness` with `parStep`, from a parent without children. It is a definition; `doppio_par_sound`
proves it of `doppio-par` (step 6c). The conclusion for the exit status 0 is the same as that of `Doppio.sound`, word for word, apart from
`fileArgPar`, which knows `--jobs`.

The proof, in outline. For each range, the child's run from its start state is a run of `rg_cl_fold`, so it ends with an exit whose
status 0 implies `RangeClaim` of the range (`kid_ends`); a reported status 0 gives this to the parent; at the end of the waiting
loop all ranges have it (`wait_run`, `ranges_claimed`); and `accOwnB_of_ranges`, by `recombine_loopJ`, turns that into the
acceptance of the whole list.

## 5. Implementation steps

### Step 0: measure (done, except Mathlib)
Results are in section 2. The unmodified binary rebuilt here with binutils 2.42 is byte-identical to
`checker/bin/doppio`. Still to do, on a machine with ≥64 GB: Mathlib.

### Step 1: worker mode in assembly (prototype)
The prototype lives in a folder of its own, `checker/par/`. **`checker/asm/`, `checker/start/`, `checker/bin/`
and every Lean file stay as they are**, so the release's binary and its theorem remain valid.
`checker/par/` holds only the files that differ and a script that overlays them on a copy of
`checker/asm` and `checker/start` and builds with the existing maker.

| File (copy in `checker/par/`) | Change |
|---|---|
| `cl_entry.s` (`cl_fold`) | Before `callq cl_mark`: store `rdx` (LO) into a spare header slot `SKIP`; replace the count at `1200(%r14)` by `min(count, rcx)` |
| `decl_kind.s` | If `SKIP > 0`: decrement it and set a second spare slot `SKIPNOW = 1`; else `SKIPNOW = 0`. Then dispatch as today |
| `decl_arms.s` | In the theorem, definition and opaque arms: if `SKIPNOW ≠ 0` and the name is not special, go straight to the install (no `names_pass`, `check_constant_val`, `prop_check`, `value_check`) |
| `_start.s` | Pass LO and HI in `rdx` and `rcx`; without a range `0` and `2^64-1` |

A worker's exit status 0 speaks of its range only, so a worker prints no `verdict` line.

### Step 2: the program that forks (done)
`checker/par/start/_start.s` and `os.s`. First built as a Python launcher and splitter; both are removed.
- Combination rule: 0 if all are 0; otherwise the status of the lowest-numbered range whose status is not 0; 125 if
  that range gave 125, was killed, or could not be started or waited for. When the parent ends, Linux kills the children
  that are left.

### Step 3: recombination theorem (done)
Lake project `par/`, requiring con-leche at the pinned commit: `cd par && lake build` (about 2 minutes on 4 processors
the first time). The library `DoppioPar` needs con-leche only; `DoppioParOs` (the draft contract) also needs a few light
modules of `Doppio/` and Kraken.

### Step 4: model-level proof (stage 2; done)
In `par/DoppioParModel/` (section 4.2), without a change to an existing file of the release: `cd par && lake build
DoppioParModel`, about 11 minutes on 4 processors from nothing. The model has no skip state: `RangeFold` tells
the records before the range by their place in the list, where the assembly counts down at offset 2560.

### Step 5: assembly-level proof (stage 3; done for `rg_cl_fold`)
The goal is `WorkerFold`: when `rg_cl_fold` with a range returns 0, the model has such a fold.

**The release's text stays, and the new routines stand behind it.** The first program replaced `cl_entry.s` and
`decl_kind.s`. The release states its composition for hosts of its own text (`HostOf Version37.code`, in 971 Lean files), so
a changed text would have meant to state and check all of it again. Now `rg_cl_fold`, `rg_drv_fold`, `rg_decl_step`,
`rg_decl_gate` and `rg_decl_kind` are further routines. They need their own names: Kraken wants every label of a program
once. A contract that holds where only the release's instructions may be executed holds where more may be executed
(`meets_moreCode`), so the release's theorems can be used as they are.

**Proved** (`par/DoppioParAsm/`, `cd par && lake build DoppioParAsm`):

| File | What |
|---|---|
| `Text.lean` | the code in the proofs is the code in `checker/par/asm/*.s` |
| `Kind.lean` | `rg_decl_kind` with the counter: `recordM` while it is not 0, the release's check by kind after that |
| `Gate.lean`, `StepText.lean`, `FoldText.lean` | the other three routines, with the release's proofs under the new names |
| `Counter.lean`, `CounterFold.lean` | the counter as a part of the state; `rg_drv_fold` with `lo` in it runs `RangeFold` from `lo` |
| `View.lean`, `RecStep.lean`, `Facts.lean` | what the release's memory view, flush, cursor and `env_facts_ok` need of a recorded declaration, at the release's own view |
| `MoreCode.lean`, `Lift.lean`, `Restrict.lean`, `Beside.lean` | the release's contracts and view carried to a program with more code |
| `Whole.lean`, `Gates.lean` | **`drvFold_beside`**: all of it together, at the release's view, model and flush |
| `EntryText.lean`, `EntryCounts.lean`, `EntryHead.lean`, `OpenLight.lean` | `rg_cl_fold` from its label to the call of `cap_tiers` (**`er_entry`**): a guard returns 3; otherwise LO stands at 2560 (`lo_gap`: 2560 is one of `gapOffs`), the count at 1200 is `min(count, HI)`, and the registers are saved. `OpenLight.lean` holds copies of release lemmas whose own file is too large to build here |
| `Cut.lean`, `CutFold.lean`, `CutClaim.lean` | the release's view with the first `n` records (`CutView`); the walk from `cap_tiers` through a fold over them (`cutFold_runs`); what its exit 0 says is `RangeClaim` (`rangeEnd_claim`) |
| `EntryFirst.lean` | **`first_try`**: from the label, a run returns 3, or returns 0 and the worker's fold from `lo` over the first `hi` records has ended (`RangeEnd`), or gives up at one of the three exits |
| `EntrySecond.lean` | `Tries`: what the first and the later tries have to do. **`fold_rangeClaim`**: from it, an exit 0 of `rg_cl_fold` is `RangeClaim` for `lo` to `hi`. `later_last`: the last leg of a later try, the release's `drv_fold` over the first `hi` records |
| `PartsMore.lean` | the release's parts (`PartsF2`) at a host with more code |

These hold for any parts that meet their hypotheses. **At the release's own parts** (`par/DoppioParAsm/Release/`, `cd par && lake build
DoppioParAsmRelease`):

| File | What |
|---|---|
| `ViewCells.lean`, `ViewFree.lean` | `loFree_of`: no writable cell of the release's view lies at 2560, in both maps |
| `Cycle.lean`, `LowStart.lean`, `LowHead.lean`, `LowTurn.lean`, `LowRounds.lean`, `LowLeg.lean`, `Second.lean` | **`tries_of`**: the first and all later tries. A later try goes over the records from 0 to `min(count, HI)`, more than the child's range: `cl_mark` copies the state block after LO is stored and the count is lowered, and `cap_restart` puts that copy back |
| `FoldAt.lean`, `ClaimAt.lean` | the hypotheses of `drvFold_beside` at the release's routines (`rangeFold_at`); the end of the fold is `RangeClaim` (`rangeEnd_at`) |
| `ViewMore.lean`, `PartsAt.lean` | the release's parts and the cut call of `cap_tiers`, beside more code; `Rest` |
| `ClFold.lean` | **`cl_fold_claim`**, **`cl_fold_claim_with`**: everything joined, with `Rest` as a hypothesis |
| `ParseLeaves.lean` | `parse_leaves`: the release's `cl_parse` leaves the memory (`Between`) that `cl_fold_claim_with` asks for |

`Rest` put in (`par/DoppioParAsm/Closed/`, `cd par && lake build DoppioParAsmClosed`): `rest_of` in `Front.lean`, `rest` and
**`cl_fold_claim_closed`** in `Whole.lean`.

**Found on the way:** a recorded declaration whose name is declared already must not go to the install routine, whose
contract asks for a new name. So `rg_decl_kind` tests that and leaves such a declaration to the full check, which rejects it.

**What `cl_fold_claim_closed` says.** Take a program that is the release's text with more behind it, the five texts of the worker among
that. A run from the label `rg_cl_fold` ends at the caller. The answer is 1, 2 or 3, or it is 0, and then con-leche accepts the
records `lo` to `hi - 1` of the file, each in the environment of all the records before it (`RangeClaim`). Its hypotheses:
- `h64`: Lean's `System.Platform.numBits` is 64, as the release's headline assumes;
- the call (`hcall`): by the calling convention, with the pins, the text's image and the work region in memory, and in the work
  region what `cl_parse` leaves (`Between`), at the same parts;
- `GivenAt`: the arguments of the release's call of `cl_fold` in their registers, `lo` in `rdx`, `hi` in `rcx`, the code apart from the
  memory that is written, and the access to pins, work region, stack word and image;
- the places of the texts: the release's code and data, and the worker's five texts.

`cl_fold_claim_with` is the same with `Rest` in the place of `h64`: three theorems of the release (`GClosedKC.g_closedKC`, the contracts of the
checker proper; `TopBF.fRec2P` and `TopBF.hfr2_fRec2P`, the front of `cl_fold` and what it leaves in memory).

There are no statement files of its own for this: what a child is called with and what its 0 means stand in the hypotheses and
the conclusion of `cl_fold_claim_closed`, and step 6c takes them from there.

**What it needs.** No large machine: 4 processors and 15 GB of memory with 28 GB of swap built all of the release that was needed so far. Two files take about 20 GB
each: `ConLecheX86Text/PinData_7dff9c53.lean` (36 minutes) and `ConLecheX86/F2/Compose/ClosedUses.lean` (2 hours, most of it swapping while Lean gives
memory back), which only `PartsAt.lean` and the files that import it need. Build nothing else beside these two.
The 5000 modules that `Closed/` needs beyond `Release/` took 2 hours and 40 minutes, with 3 processes of about 2 GB each.
The build folders take 18 GB of disk.

### Step 6: start code, headline, bytes (stage 4)
6a. The contract and the statement: review the draft in `par/DoppioParOs/Contract.lean`; tests on a real Linux that compare it
with what the calls do, as `checker/start-tests/` does for the first six.
   For the call of `rg_cl_fold`: the release's own statement about its two calls (`TwoStepF2Own`) says only that *some* invariant holds between
   them. `cl_fold_claim_with` names it (`Between`), so the start code's proof has to take the contract of `cl_parse` from below that
   statement, at the same parts: `parse_leaves` (`par/DoppioParAsm/Release/ParseLeaves.lean`).
6b. The start code: everything up to `cl_parse` is `checker/start/_start.s` but for `--jobs`, so its proof
(`Doppio/Start/Args.lean`, `Calls.lean`, `Whole.lean`) is the model. New: the choice of the cut points (ends, reads only
the work region, changes no memory, the divisor is not 0), the fork loop (invariant: the children in the list have the
ranges from `HI` to 2^64-1, and their pids are in the table), the child, the waiting loop.

**Proved** (`par/DoppioParStart/`, `cd par && lake build DoppioParStart`), for the text of `checker/par/start/_start.s` that Lean
reads, with the calls of `os.s` as single steps:
- `cut_ends` (`Cut.lean`): the choice of a cut point ends, whatever is in the work region. It reads only the work region,
  changes no memory, and does not divide by 0. Which point it takes is not said.
- `kid_ends` (`Child.lean`): from its first instruction, every run of a child ends in `os_exit` with a status of 0 to 3, and with
  0 only if the claim holds of its range.
- `workers_started` (`Fork.lean`): from behind `cl_parse`, the code goes to the call for the whole list, or comes to the waiting
  loop with 2 to 16 ranges, the first from 0, each to where the next starts, the last to 2^64-1. For every range the table
  has the pid of a child as in `kid_ends`, or the note that its fork failed. No two ranges have the same pid.
- `ranges_claimed` (`Fork.lean`): if no fork failed and every child may be reported with 0, the claims hold in the form that
  `accOwnB_of_ranges` takes.
- `wait_run` (`Wait.lean`): the waiting loop ends, and the parent's 0 needs a reported 0 of every range.
- `args_read` (`Args.lean`), `parsed_run` (`Setup.lean`), `ready_run` and `fold_run` (`Calls.lean`): the command line with `--jobs` (1 to 16),
  the file and the memory, `cl_parse`, and the call of `cl_fold` for the whole list when there are no children. The release's proofs for this text.
- `start_ends` (`Whole.lean`): all of it together, from the kernel's entry to `os_exit`: 0 to 3 or 125, and 0 only if the FILE of the
  command line was opened, read to its end, and `good` holds of its bytes. For every answer of every call and every way of the children to end.

**Taken as hypotheses** (`Assumed`): what `cl_parse`, `cl_fold` and `rg_cl_fold` do; that the claims of all ranges together give `good`; the place
of the texts; `OsEntries`, as in the release; and the contract of the calls (`parentStep`, `kidStep` in `Step.lean`).

`WorkerStepAt`, the hypothesis about `rg_cl_fold`, asks for a run of Kraken's plain step. Until 2026-12-29 it asked for the release's checked step, in
which no instruction outside the release's text may be executed. `rg_cl_fold` stands behind that text, so nothing could have satisfied it, and
what was proved from it would have said nothing.

6c. From there to the bytes. **Proved** (`par/DoppioParLink/`, `cd par && lake build DoppioParLink`):
- `workerStep_of`, `parseStep_of`, `foldStep_of`, `all_of` (`Fold.lean`): the hypotheses of `start_ends`, from the statements of step 5 and of the
  release; together `routinesDo_of` (`Headline.lean`). `all_of` needs that a file has at most 2^64-1 declarations (`hlen` of
  `accOwnB_of_ranges`): `list_count` (`Count.lean`), because con-leche's parser gives at most one more than the file has bytes.
- `parent_run_file` (`Steps.lean`): `parentStep` and `kidStep` are what the bytes do by the contract in `par/DoppioParOs/Contract.lean`.
- `LayerPar.runs` (`File.lean`) and `LayerPar.soundness_of` (`Headline.lean`): `SoundnessPar` of every program file with a `LayerPar`, when the
  routines do what `RoutinesDo` says. A `LayerPar` is what the release's `Layer` is: the file holds the texts where its headers say.

- `Doppio.Par.binaryLayer`: the `LayerPar` of `doppio-par`, SHA-256 `3af8d781225aa0dab7e2d8a29b490901afe7207aa6539c16a052421c7e8e7b12`
  (`bash checker/par/layer.sh`, as `checker/bytes-layer.sh` for the release): 585 parts of the code and 2178 of the tables, with nine routines for
  six and the worker's text behind the release's. The Lean files are generated from the binary and not tracked by git.

- `text_closed` (`par/DoppioParTheorem/Closed.lean`): the release's text with the worker's routines behind it is closed, from the release's `f2_closed`.
- `routines_do` (`Routines.lean`): `routinesDo_of` at `cl_fold_claim_closed` (step 5), `parse_leaves` and `fold_leaves` (the release's two calls, all at
  the same parts), and the release's `pinTie`. Its one premise is that Lean's words have 64 bits, as in the release's `sound`.
- `doppio_par_sound` (`Headline.lean`): `SoundnessPar` of the binary, with its SHA-256.

`bash checker/par/layer.sh --theorem` makes all of this from the binary and the sources. From nothing it took about 6 hours on 4 processors with 15 GB
of memory and 24 GB of swap; `ConLecheX86.F2.Compose.ClosedUses` alone took 80 minutes there.

**Open after 6c:**
1. A review, by a person who knows Linux, of the contract of `clone`, `wait4` and `prctl` (6a). It stays trusted.
2. The check by further checkers (export, con-leche, Doppio itself), as steps 4 to 7 of `check.sh` do it for the release.

### Step 7: tests
Done for the program as it is, by `checker/par/test.py`, except for the retry path. No file here fills the tables:
clearing them (`cap_flush`) was tried with a scratch build that does so after every declaration (60 arena files, 2 and 3
children, no difference); starting again (`cap_restart`) in a
child was tried with a scratch build in which every child gives up its first try (230 arena files below 3 MB, 3 children,
no difference). `test.py` has no test for either.
- Equivalence: for several N, same exit status as `checker/bin/doppio` on every arena file.
- Fault injection: corrupt one theorem per chunk; the answer must be 1.
- Coverage: a bad declaration at each cut point and at cut ± 1 must be rejected; the tests must
  fail for a program whose ranges have a gap (tried with planted mistakes).
- Skipped statements: a theorem with an ill-typed statement, a duplicate name, or an undeclared constant, once
  per chunk, must be rejected by the owning worker whatever the later workers say.
- Speed: wall time and memory for 1, 2 and 4 workers on Init, Std and Lean, against the table in section 2.
- Retry path: small `--work-gib` (14-16) to force flushes inside a range worker.
- Non-skippable failures (bad inductive, foreign axiom, duplicate name): same status from every worker
  that reaches them.
- Start-code tests for the new option (malformed numbers → 125).

### Step 8: CI
Parallel arena run and fault injection in `checker-ci.yml`; a job building `par/` and printing the axioms
of `recombine`; `verify-proofs.yml` unchanged in mechanism.

## 6. What can be done where

Present in the container: `as`/`ld` 2.42, `llvm-objdump`, `objcopy`, `python3`, `gcc`, `strace`. Lean 4.37.0 can
be installed with elan (tried), and `leanexport` then makes exports of Init, Std and Lean. 4 cores, 15 GB RAM.

| Work | Here | Needs a large runner |
|---|---|---|
| Assemble and link, arena tests, fault injection | Yes | |
| Parse/fold timing on small files | Yes | |
| Mathlib timing with N workers | No (one run peaks at 10.65 GiB) | Yes, about 64 GB for N=4 |
| `par/`: recombination, draft contract | Yes, 2 minutes | |
| Stage 2 model proofs | Yes, about 11 minutes and 3 GB of memory | |
| Stages 3-4, `layer.sh --theorem` | Yes, with 24 to 28 GB of swap; about 6 hours from nothing | |
| `check.sh`, and the same check for `doppio_par_sound` | Not tried | Yes |

## 7. Risks

Written before the proof. The theorem settles 1, 2, 3 and 11 (nothing in it rests on them), and 10 is past. 4 to 9 remain.

1. **Hidden dependence on having checked earlier values** (node marks written by `res_mark`, `Facts.res`
   in `ConLecheX86/M2/Facts.lean`). For the model it was there (`Char.ofNat`, decision 3), and is dealt with. Not every
   assembly consumer of the marks was read.
2. **Placement lemmas depend on the file list's shape**; adding or removing an assembly file changes most
   of them. For the release's text nothing changed, as the new files come behind it (step 5); the bytes layer has its own
   script, `checker/par/layer.sh` (step 6c).
3. **Truncating the count slot**: the fold contract ties the order array's length to it
   (`Cap16/DrvFoldF.lean:77-88`).
4. **Status 2 and 3 can differ from sequential**: a worker starts with empty memo tables, so exhaustion can
   appear or disappear. Soundness is unaffected.
5. **A worker downstream of a bad declaration** can run very long. Linux kills it when the parent ends. One gap: a child
   that has not yet called `prctl` when the parent ends lives on until it is done. This costs time and memory, not
   correctness; to close it takes `getpid` and `getppid`.
6. **Memory**: each worker needs its own memory for the work, about 1.3 GiB for `Lean`; only the parse is shared.
7. **Parsing limits the speedup.** One process parses the whole file, about a fifth of a single-threaded run, while the
   others do not exist yet. Going much beyond 3x needs a parallel parser, with a proof of its own; decision 5 has
   measurements of one design. Registering is small (section 2).
8. **The contract of the new calls is trusted.** A mistake in it would make the theorem say too much. Weigh every clause
   of `par/DoppioParOs/Contract.lean` against Linux, above all that `wait4` reports the end of this very child.
9. **Skewed chunks**: weights by the size of the expressions ignore small-but-slow proofs.
10. **Proof iteration speed** for stages 3-4: the dominant schedule risk.
11. **Skipping the statement check too** removes more of what the code may silently rely on (duplicate names,
    `cv_resolve` marks, literal-shape checks). A declaration later in the file must never be accepted by its
    owner *because* an earlier one was skipped, unless that earlier one is itself rejected by its owner.

## 8. Not determined

- Mathlib's parse/fold split, post-parse memory and registering cost.
- How `check.sh` and `tools/check-planted/planted.py` change for a second headline theorem.
