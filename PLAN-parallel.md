# Plan: parallel Doppio (range workers + verified recombination)

Status: a plan, written from reading the repo and con-leche (commit e3f386a), with timings measured on the
unmodified checker. Every statement about Lean proofs is from reading, not compiling.

**Decided:** workers skip proofs, definition bodies *and* statement checks before their range (decision 3).
Workers are separate processes in the prototype (decision 1, option A). The prototype comes first, the proofs
after it. The goal is a proof about the bytes of the binary (stage 4).

**Progress:** steps 0 to 2 are built and tested (`checker/par/`, see its README). No proof is written yet. The
prototype differs from step 1 below in three ways: one header slot (offset 2560) instead of two; the skip is a jump from
`decl_kind.s` straight to the install routines, so `decl_arms.s` is unchanged; and the launcher takes no pipes.
Measured with 4 workers: 1.7x to 1.9x on Init, Std and Lean. Independent tests found no wrong yes from the worker.
They found one in the launcher (it read an empty input when started with standard input or output closed), now fixed:
the launcher is trusted code, and this is the kind of mistake that no planned proof would catch.

## 1. The architecture in plain language

- Today Doppio checks declarations one after another. Each is checked, then installed into the environment
  so later ones can use it.
- For a theorem or a definition that has three parts: check the statement, check the proof or body, and
  record it in the environment. Only the record is needed to *use* the declaration later.
- A **worker** is Doppio given a range `[LO, HI)` of declaration positions. Before `LO` it only records
  theorems, ordinary definitions and opaques; inside the range it does the full check; it stops at `HI`.
  Inductive types, axioms, quotients and the special built-in definitions always get the full treatment.
- A **launcher** starts N workers on the same file with ranges that tile `0..∞` and answers yes only if
  every worker says yes.
- A **splitter** picks the cut points so the chunks take about equal time. It affects speed only, never
  correctness.
- Why this is sound: each worker's yes means "assuming everything before position k is fine, declaration k
  is fine" for every k in its range. If every position belongs to some worker, a short induction turns
  that into "the whole file is fine". That induction is the **recombination theorem**.
- A worker never has to trust the unchecked prefix. If the prefix is wrong, the worker that owns the wrong
  declaration says no.
- Run without a range, the worker binary is meant to behave exactly as today's Doppio.

```
                 file.ndjson
                      |
   splitter (untrusted, speed only): cut points 0 < c1 < c2 < c3
                      |
      +---------------+---------------+---------------+
   worker 0        worker 1        worker 2        worker 3
   [0,c1)          [c1,c2)         [c2,c3)         [c3,inf)
   parse           parse           parse           parse
   check 0..c1     install 0..c1   install 0..c2   install 0..c3
                   check c1..c2    check c2..c3    check c3..end
      |               |               |               |
      +------- launcher: status of the lowest-numbered worker that is not 0, else 0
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

Recommendation: **A first**. The worker core is the same for both; B can be added later.

A better B worth knowing: the parent walks the declarations in install-only mode and forks a child at each
chunk boundary. This saves processor time and memory, not much waiting time; and coverage becomes a loop
invariant instead of a launcher duty.

### Decision 2: how far verification goes (stages)

| Stage | Delivers | Lean theorem | Tested only | Trusted |
|---|---|---|---|---|
| 1 | Prototype binary with `--range`, launcher, splitter, recombination theorem | `recombine` (pure, depends only on con-leche) | That workers satisfy the range claim; verdict equality with sequential Doppio | Worker assembly, launcher |
| 2 | Model-level proof | The working model with skip satisfies the range claim | That the assembly implements that model | Assembly-to-model for changed functions, launcher |
| 3 | Assembly-level proof | `cl_fold` with a range meets the two-call statement with the range claim | — | Start code changes, bytes, launcher |
| 4 | Binary-level proof | `Doppio.soundRange` about the bytes of the new binary; `Doppio.sound` unchanged for runs without a range | — | Launcher (tiling, same bytes, AND of exit codes) |

The target is stage 4. The stages are the order of work, not a menu: each rests on the one before it. The
prototype comes first because the proofs are tied to the exact code. Stages 3 and 4 need a large build machine.

### Decision 3: what a worker skips before its range (decided)

All three: **theorem proofs, definition/opaque bodies, and statement checks**. The worker that owns the
declaration does them. `WorkerClaim` (section 4.1) allows this as it stands: its claim about position k already
assumes that con-leche accepts everything before k.

Never skipped, because later checks rely on what they establish: inductive blocks, axioms, quotients, the
`String` gate, and definitions and opaques with a special name (certified `Nat` and byte operations,
`Nat.div`/`Nat.mod`, `String.ofList`/`Char.ofNat`, `Lean.reduceBool`/`Lean.reduceNat`).

Cost for the proof: for a skipped declaration every fact that the arm link now takes from the two checks (the
type is a type, the constants resolve, the name is new) has to come from the hypothesis that con-leche accepts
the prefix.

### Decision 4: the splitter

- **Static contiguous ranges, external splitter** (recommended for v1). One pass over the file; a
  declaration's weight is the bytes since the previous declaration line. Cut at equal cumulative weight.
  Unverified by design.
- **Oversplit + pool**: more parts than cores. Balances better, pays the install-only prefix per part.
- **Dynamic work-stealing with shared memory**: needs a concurrency proof. Not recommended.

Only coverage must be verified: every position is in some worker's range. With ranges `[c_i, c_{i+1})`,
`c_0 = 0`, last `HI = 2^64-1`, that is arithmetic on the command lines. An inductive block is one record,
so it is never cut.

## 4. The Lean statements

### 4.1 Recombination (pure; stage 1)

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

```lean
def RangeAcceptsOwn (b : ByteArray) (lo hi : Nat) : Prop :=
  ∃ pre r, Frontend.builtinPreludeE = .ok pre ∧ Frontend.parseChunks [b] = .ok r ∧
    Doppio.Par.WorkerClaim natOpPinSets (Frontend.preparePrelude pre r.decls).toList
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

```lean
def SoundnessRange (f : File) (digest : Nat) : Prop :=
  f.sha256 = digest ∧ (… the same `∃ p, Entry f args p` clause …) ∧
  ∀ args p, Entry f args p →
    Eventually (step f) (fun q => ∃ status, Exits f q status ∧
      (status = 0 → ∃ name fd b lo hi,
        fileArg (args.drop 1) = some name ∧ rangeArg (args.drop 1) = (lo, hi) ∧
        q.input = some ⟨name, fd, b, true⟩ ∧ RangeAcceptsOwn b lo hi)) p

theorem soundRange (h64 : System.Platform.numBits = 64) : SoundnessRange binary 0x<new sha>
theorem sound      (h64 : System.Platform.numBits = 64) : Soundness      binary 0x<new sha>

/-- Pure: ranges that tile, all accepted on the SAME bytes, give today's three conclusions. -/
theorem sound_of_ranges {b : ByteArray} (cuts : List Nat) (h0 …) (hlast …)
    (h : ∀ i, i + 1 < cuts.length → RangeAcceptsOwn b cuts[i]! cuts[i+1]!) :
    ∃ r, parseChunks [b] = .ok r ∧ (… checkDeclsPure accepts …) ∧ (… model, no False …)
```

Outside Lean in option A: that the N processes were started with tiling ranges, that each read the same
bytes, and that the launcher reported 0 only when all did.

## 5. Implementation steps

### Step 0: measure (done, except Mathlib)
Results are in section 2. The unmodified binary rebuilt here with binutils 2.42 is byte-identical to
`checker/bin/doppio`. Still to do, on a machine with ≥64 GB: Mathlib.

### Step 1: worker mode in assembly (prototype)
The prototype lives in a folder of its own, `checker/par/`. **`checker/asm/`, `checker/start/`, `checker/bin/`
and every Lean file stay as they are**, so today's binary and its theorem remain valid until step 5 moves the
new code over. `checker/par/` holds only the files that differ and a script that overlays them on a copy of
`checker/asm` and `checker/start` and builds with the existing maker.

| File (copy in `checker/par/`) | Change |
|---|---|
| `cl_entry.s` (`cl_fold`) | Before `callq cl_mark`: store `rdx` (LO) into a spare header slot `SKIP`; replace the count at `1200(%r14)` by `min(count, rcx)` |
| `decl_kind.s` | If `SKIP > 0`: decrement it and set a second spare slot `SKIPNOW = 1`; else `SKIPNOW = 0`. Then dispatch as today |
| `decl_arms.s` | In the theorem, definition and opaque arms: if `SKIPNOW ≠ 0` and the name is not special, go straight to the install (no `names_pass`, `check_constant_val`, `prop_check`, `value_check`) |
| `_start.s` | Parse `--range LO HI`; pass in `rdx`, `rcx`; default `0` and `2^64-1` |

A worker's exit status 0 speaks of its range only. The worker must not print the line `verdict 0` for a proper
range, so that nobody takes it for a yes to the file.

### Step 2: launcher and splitter
- `checker/par/split.py`: one pass, declaration-line byte offsets, cumulative weights, N-1 cut points. It has to be
  fast: its time adds to the total, and a whole run on `Lean` takes 5 seconds.
- `checker/par/doppio-par`: runs the splitter, starts N workers, combines.
- Combination rule: 0 if all are 0; otherwise the status of the lowest-numbered worker whose status is not
  0; 125 if a needed worker gave 125 or was killed. Once a worker fails, later workers may be killed;
  earlier ones must be awaited.

### Step 3: recombination theorem
Standalone Lake project `par/` requiring con-leche at the pinned commit: `WorkerClaim`, `recombine`,
`recombine_ranges`, `#print axioms`.

### Step 4: model-level proof (stage 2)
`ConLecheX86/M4a/Arms.lean` (skip state), `ModelLink.lean` (`ArmOK` extra hypothesis), `ArmLinks.lean`
(`thmM_link` first), `TopLink.lean` (`LinksR`, `foldR_claim`).

### Step 5: assembly-level proof (stage 3)
New text `ConLecheX86Text/Version38.lean`; re-prove `decl_kind`, `value_check`, `cl_fold` entry; carve the
two header slots; statement files (`CallArgsR`, `ClaimRange`, `Check/FinalTwoStepRange.lean`).

### Step 6: start code, headline, bytes (stage 4)
`Doppio/Start/CommandLine.lean` (`rangeArg`), `Doppio/Start/Args.lean`, `Calls.lean`, `Whole.lean`;
`Doppio/Headline/Statement.lean` (`SoundnessRange`); `Doppio/Headline.lean`; regenerate the bytes layer
(`checker/bytes-layer.sh`), update the sha in `check.conf`, `Doppio/Headline.lean`,
`Doppio/Headline/Claim.lean`, `README.md`.

### Step 7: tests
- Equivalence: for N in {1, 2, 3, 4, 8}, same exit status as `checker/bin/doppio` on every arena file.
- Fault injection: corrupt one theorem per chunk; the launcher must say 1 and the owning worker must fail.
- Coverage: a bad declaration at each cut point and at cut ± 1 must be rejected; a launcher self-test must
  fail if ranges have a gap.
- Skipped statements: a theorem with an ill-typed statement, a duplicate name, or an undeclared constant, once
  per chunk, must be rejected by the owning worker whatever the later workers say.
- Speed: wall time and memory for 1, 2 and 4 workers on Init, Std and Lean, against the table in section 2.
- Skip correctness: `--range k k+1` with a bad declaration before k must be safe; after k must say 0.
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
| `par/` recombination project | Probably (untested) | Fallback |
| Stage 2 model proofs | Unknown | Likely |
| Stages 3-4, `bytes-layer.sh`, `check.sh` | No | Yes |

## 7. Risks

1. **Hidden dependence on having checked earlier values** (node marks written by `res_mark`, `Facts.res`
   in `ConLecheX86/M2/Facts.lean`). The model side was read, not every assembly consumer of the marks.
2. **Placement lemmas depend on the file list's shape**; adding or removing an assembly file changes most
   of them. Hence step 1 changes existing files only.
3. **Truncating the count slot**: the fold contract ties the order array's length to it
   (`Cap16/DrvFoldF.lean:77-88`).
4. **Status 2 and 3 can differ from sequential**: a worker starts with empty memo tables, so exhaustion can
   appear or disappear. Soundness is unaffected.
5. **A worker downstream of a bad declaration** can run very long; the launcher must kill later workers
   once an earlier one fails.
6. **Memory**: N workers each hold a full parse.
7. **Parsing limits the speedup.** Every worker parses the whole file, about a fifth of a single-threaded run.
   Going much beyond 3x needs a parallel parser, with a proof of its own. Registering is small (section 2).
8. **Workers read the file separately**: the launcher should hash the file before and after, or copy it.
9. **Skewed chunks**: byte-size weights ignore small-but-slow proofs.
10. **Proof iteration speed** for stages 3-4: the dominant schedule risk.
11. **Skipping the statement check too** removes more of what the code may silently rely on (duplicate names,
    `cv_resolve` marks, literal-shape checks). A declaration later in the file must never be accepted by its
    owner *because* an earlier one was skipped, unless that earlier one is itself rejected by its owner.

## 8. Not determined, and assumptions

- Mathlib's parse/fold split, post-parse memory and registering cost.
- Whether `par/` and the `M4a` closure build within 15 GB.
- Which header offsets are in `gapOffs` (definition not evaluated).
- That fold position = prelude records + declaration number in the file, up to con-leche's reordering.
- That nothing at fold time besides `drv_fold.s:9` reads the count slot (from grep only).
- That skipping `check_constant_val`, `prop_check` and `value_check` leaves the arms' later steps valid in the assembly, not only in the
  model.
- The size of stages 3 and 4 in lines or weeks.
- How `check.sh` and `tools/check-planted/planted.py` change for a second headline theorem.
