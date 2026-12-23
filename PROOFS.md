# A guide to the proof folders

**Where to begin.** The theorem about the checker's assembly is `version14_two_step_own` in `Check/FinalTwoStepOwn.lean`; its proof is
`twoStep_top_of`, in `Hand/Own/TwoStepTop.lean`, applied to four facts about the text; the fourth, `twoStepF2_A_closed_own`, is what the
folders below prove. Its statement is `TwoStepOwnVersion14` in `Check/TwoStepVersion14.lean`, built from `Check/TwoStepStatement.lean`
and, below it, `ConLecheStatement/TwoCalls.lean`. It says: when the caller hands over the input and a work region of zero bytes,
`cl_parse` returns; when its answer is PARSED and `cl_fold` is then called with the same arguments and the work region as it was left,
`cl_fold` returns; both touch only what they may; and the answer ACCEPT means that con-leche's pure checker accepts the input at
con-leche's own built-in prelude and pin list. What it assumes is written in it: that Lean is a 64-bit build, that the two are called as
the System V convention says, and that the code, the input and the work region lie apart and inside the address space. It says nothing
about the other answers. Beside it, `version14_two_step_some` in `Check/FinalTwoStepSome.lean` says the same at some prelude and some pin
list; it follows from the first. The program is the text `Text.Version14`. No file of the tree has a hole (`sorry`); `check.sh` prints the
axioms of the headline theorem.

**How the proof is built.** `X86WP/` proves rules for single x86-64 instructions, calls and loops from Kraken's semantics, and
`AsmRead/` turns the `.s` files into Lean terms, the *texts* of `ConLecheX86Text/`. For nearly every assembly function, `Prove/`,
`F2/` and `Hand/` prove a *contract*, given the contracts of the functions it calls: the function returns what a Lean function, in
most cases one of the *working model*, returns, or it leaves the whole checker through one of three exits: reject, decline, or
exhausted (it ran out of memory or steps). The working model (`M1/` to `M6/`) is con-leche's algorithm on *handles* (offsets of
nodes in one memory area, the *arena*) instead of terms, and its *link* theorems (`M4a/Final.lean`) say that what it accepts,
con-leche's pure checker accepts. `F2/Compose/`, on top of the lemmas in `Compose/`, puts the contracts together for the whole
program, and `Hand/Own/` takes the last steps.

A comment on a `def` says what the property is, not that it holds. Only a `theorem` or `lemma` is proved.

## The folders

The first four are at the top level, all others under `ConLecheX86/`.

| Folder | What it holds | Files |
|---|---|---|
| `X86WP/` | rules for instructions, calls, loops and memory; contracts (`Contract.Meets`); the tactic `xstep` | 46 |
| `AsmRead/`, `AsmRead.lean` | the command `asm_text`: `.s` files, read by Kraken's parser, become Lean terms | 5 |
| `ConLecheX86Text/` | the texts: `S.fn.<file>` is the code of one file of the text `S`, `S.code` all code, `S.rodata` the tables | 44 |
| `ConLecheStatement/` | what the final statements are written with: the memory predicates, the placement of a text, the two calls | 5 |
| `Check/` | the statements, the condition that a text is closed, `version14_two_step_own` and `version14_two_step_some` | 11 |
| `Isa/` | facts about Kraken's step: from a contract to the statement; flags, bits, bytes of the data tables | 14 |
| `M1/` | model: the store of nodes, one node per term; `decodeE` reads a handle back as a con-leche term | 15 |
| `M2/` | model: results kept from one declaration to the next, and what the flush does to them | 20 |
| `M3a/` | model: substitution walks, application spines, iota reduction, `whnfCore` | 47 |
| `M3b/` | model: type inference, projections | 17 |
| `M3c/` | model: `whnf` with delta unfolding, definitional equality | 16 |
| `M3k/` | model: the reduction state, its memo tables, and the induction over the mutual recursion | 17 |
| `M4a/` | model: environment, the check of every kind of declaration but inductive blocks, the fold over all | 52 |
| `M4b/` | model: the check and the installation of inductive blocks | 60 |
| `M5/` | model: the parser, the renumbering of the input's ids, and the preparation of the parsed records | 15 |
| `Level/` | model: the comparison of universe levels by a search, and the proof that its answers are con-leche's | 3 |
| `M6/` | model: con-leche's built-in terms and its pinned definitions of the `Nat` operations | 17 |
| `Prove/` | contracts of the assembly functions and, for nearly all, their proofs, by function family | 1622 |
| `Compose/` | lemmas that join the contracts of `Prove/`; `F2/Compose/` builds on them | 190 |
| `FlushCone/` | the flush: `cap_promote` proved; `cap_rehash` stated (proved in `F2/Flush/`). `cap_flush` is in `F9/` | 114 |
| `F2/` | model, contracts, proofs and composition for the checker's own layout of the arena | 4771 |
| `Hand/` | functions and memo tables that `Text.F2` has not, or not in this form; the last steps to the top | 623 |
| `Cap16/` | contract and proof of `drv_fold`, the loop over the declarations, with its test for a flush; for `Text.Version14`: `F2/Cap16/` | 1 |
| `Carry/` | the step from `Text.F2` to `Text.Version14`: for 255 files it shows, each by `rfl`, that they are the same program in both | 1 |
| `Pilot/` | the proof of `pilot_nat_add`; natural numbers as lists of 64-bit words (`natOfWords`) | 3 |
| `Tactic/` | `xentU2`, a tactic for entailments between memory assertions | 1 |

**Three generations of the text.** `Prove/`, `Compose/` and `FlushCone/` see the arena as a list of 64-bit words. They speak of
`Text.Checker3C16`, `Text.Checker5` and of small texts of a few functions each; `Compose/CutTie*.lean` shows by `rfl` that these hold the
same programs. `F2/` sees the arena as a list of 32-bit units, in which an application, lambda or pi node takes 12 bytes, as in `Text.F2`
and `Text.Version14`; it uses from the other three what does not depend on this difference.

**Inside `F2/`:** `Model*/`, `Store/` the model and the store in 32-bit units; `Prove/` the contracts, in the subfolders of `Prove/`;
`Flush/`, `FlushCone/`, `Cap16/` the flush; `Walk/`, `Entries/` the entries `cl_parse` and `cl_fold`; `Compose/` the whole program
(`Placed3/` the place of every file, `Supply/`, `Values/` and `Closed/` contracts with their callees filled in); `Roots/` lemmas that many of them use.
`Hand/` has the same names for what it adds.

## The short names

**Function families.** The structures `All<family>` in `F2/Compose/Fields<family>.lean` list the contracts of the functions of `F4`, `F5` and
`F8`; `F4` has three (`AllF4`, `AllF4b`, `AllF4cLeq`).

| Name | Meaning |
|---|---|
| `F0` | layout of the work region (`entry_layout`), the exits `cl_reject`, `cl_decline`, `cl_exhausted` |
| `F1` | the parser `fr_parse`: `ps_`, `pf_`, `pg_`, `pi_`, `pv_` read and check a line (not `pi_residual`: `F7`), `pa_` makes its nodes or its record; `rn_` renumbers the ids of the input and is `fr_main`'s parser (folder `F1/Rn`) |
| `F2` | as a family: the store, `st_mk_*` find or make a node; folder `Store`. The folder `F2/` is not this family |
| `F3`, `F4` | natural numbers `nat_*`, folder `Nat` (but `nat_op_*`, `nat_shape`: `F9`); universe levels `lvl_*`, folder `Lvl` |
| `F5`, `F5c` | walks over terms: `inst_*` (not `inst_spine`: `F7`), `abs_range`, `lift_loose`, `wscoped`, `has_loose_bvar`; `spine`, `mk_app_n`, `const_*_at`; also the folder `Walk` |
| `F6` | the environment: `env_*`, `ovl_*`, `byte_env`; folder `Env` |
| `F7` | reduction, inference, equality: `whnf*`, `infer*`, `defeq*`, `iota_*`, `lazy_delta*`, `struct_*`, `rec_eta_*`, `major_*`, `dom_match*`, `reduce_*`, `lit_*`, `byte_lit`, `proj_field` (its model is in `F2/Models/Head/`), ... |
| `Head` | in `F2/`: the *head machine*, the files `wm_run` (with `wm_core`, `wm_proj`, `wm_force`, ...) and `wm_iota`, called by `whnf` and others: it reduces a closed term to its head form with the arguments, the let values and the universe levels in an area beside the term, and puts them in only where a term has to be kept or handed on. Its model is in `F2/Models/Head/` (`wmRunH`), its contracts are in `F2/Prove/Head/` (`wmRunC`) |
| `UwL` | in `F2/`: `unfold_whnf_c`, which unfolds a definition and goes on to the head form; its limit says down to which rank definitions are unfolded on the way |
| `F8` | kept results and memo tables: `kr_*`, `lm_*`, `pm_*`, `rule_*`, `leqv_*`; folder `Kept` |
| `F9` | the entries `cl_parse` and `cl_fold` (both in `cl_entry.s`; earlier texts had one entry, `cl_check`), the loop `drv_fold`, the check of one declaration: `decl_*`, `check_constant_val`, `consts_resolve`; its comparison with con-leche's pinned definitions: `pin_*`, `quot_*`, `dm_*`, `nat_op_*`, `byte_op_certify`, `div_mod_pin`; `decl_gate` and `sg_*`: what has to hold before and after a declaration named `String`, so that string literals can be used (folder `F9/Sg`) |
| `F10` | the work before the first declaration: `fr_main`, `bi_init`, `pr_*`, `pn_init`; the other `pn_*` build a pinned definition when it is needed; folders `Pins`, `PinsC16` |
| `F11` | inductive blocks: `ib_*` |
| `G0`, `G2` | in `F11`: opening and stripping binders, `ib_alloc`; the checks of type formers and constructors |
| `G4`, `G4T` | in `F11`: the types and rules of the generated recursors; the recursors' classes and targets (half of these lie in `F11` itself) |
| `Blk`, `Drv` | in `F11`: reading a block, installing its constants; the drivers: `ib_check_block` and its passes |
| `Nest`, `NestN`, `NestState` | in `F11`: positivity and nested occurrences: the walk, its roots, its state |
| `Iota` | the reduction of a recursor; in `F11`, comparing each rule's constructor type with what the recursor's type states (`ib_iota_parts_of`) |
| `Leaf`, `Tbl` | in `F11`: two groups of small helper functions |
| `Stream` | in `F11`: the check of the recursors as the input gives them |

**What the names in a contract speak of.**

| Name | Meaning |
|---|---|
| `Env`, `Ovl` | the installed constants; the overlay, which holds the temporary constants of an inductive block |
| `Pins`, `PinTie` | con-leche's pinned definitions of `Nat` operations (in `F9/PinsB`: of `Quot` and the standard axioms); proof that the text's bytes denote those of `Nat` |
| `Fr`, `FrPost` | the front, `fr_main` (in `Hand/Kept/`: the free range, where `Lx`, `Lpu`, ... stand); its result as the starting state of the loop over the declarations |
| `Kept`, `T1` to `T15` | tables of results in memory; most numbers are explained at `RState` in `M3k/Model.lean`. `Kept t s` in a contract is another thing and always holds |
| `Lx`, `Lpu`, `Wsc`, `Llq`, `Pwm` | in `Hand/`: memo tables that stay filled from one call to the next |
| `KOK`, `KOKL` | the invariant of the reduction state: well-formed store, the constants in memory are con-leche's, every kept result is con-leche's for its key; `KOKL` adds table T15 |
| `RM`, `RState`, `Stop` | the model's monad, its state, and its exits (reject, decline, exhausted) |
| `Knot` | the mutual recursion of `whnfCore`, `whnf`, `infer` and `defeq`, cut by fuel; `rmC` is its contract form |
| `KView`, `TierI` | how memory stands for the reduction state; the same with what an `F11` function needs besides |
| `View`, `Whole` | how bytes stand for a value of the model; the one view of the whole reduction state (`Outer`: the areas outside it) |
| `Acc` | the facts that a function may read and write the bytes it touches |
| `Tier`, `Tiers` | in `F11`: `TierI`, above; in the flush: the arena's persistent and scratch parts (`cap_tiers`) |
| `Rehash`, `Promote`, `ZeroSide` | the flush: refill the store's tables, copy what must stay, clear the memo tables |
| `ExtKeep`, `BelowKeep` | what the model does to the store: it keeps every node; it adds none below the old top |

**Parts of a proof, and parts of names.**

| Name | Meaning |
|---|---|
| `Code`, `code_eq_text`, `Tie` | a function's instructions in blocks; two programs are equal, by `rfl` |
| `Cuts`, `r_<cut>` | the labels where a proof cuts a function, with what holds there; the lemma from cut to cut |
| `Meets`, `<f>_meets` | the theorem that the code meets its contract; its callees' contracts are hypotheses |
| `Placed`, `inf3_<f>` | the program of one file is a part of the whole program |
| `Bridge` | the contract of a function carried from the form it is proved in to the form its caller asks for |
| `Edges`, `edge_<f>__<g>` | one lemma per call: the contract of `g` fits the hypothesis of the theorem about `f` |
| `C` | a contract: `lmGetC` is the contract of `lm_get` |
| `H` | a model function on handles: `whnfBodyH` |
| `C3`, `_c3` | the whole program: `Text.Version14` in `F2/`, `Text.Checker5` in `Compose/`; a contract at it. In `CutTie*.lean` it only marks an equality of programs by `rfl` |
| `C16`, `Cap16` | the form with a small work region (13.2 GiB and more), in which the arena's scratch part is flushed when it, or a table of nodes, is nearly full |
| `M` | the layout of the work region is a parameter `M : LMap` (the full one or the small one): `WholeM` |
| `2` | the store in 32-bit units: `WF2`, `StoreImgOK2`; the model functions and theorems copied to it end in `F2`. Commands make the copies (`run_cmd`, in `Hand/F2/Model2/`), so a search finds the original only: `wmRunHF2` is the copy of `wmRunH` |
| `R` | in `Hand/`: the model whose check of a term's constants also marks the nodes it has passed (`resMarkH`) |
| `Of`, `Dis` | a theorem that builds something from its parts (`allF5_of`), or the end of a function's name (`PartsOf`: `ib_iota_parts_of`); another module's hypotheses discharged |
| `Bi`, `B3`, `Lp`, `Cr`, `Uc` | `bi_init`, `b3_and_pin_ok` (a function of earlier texts), `all_lparams_defined`, `consts_resolve`, `unres_class` |
| `Wc`, `Ds`, `Ira`, `M2c`, `ILP` | in `F7` and `F5c`: `whnf_core`, `defeq_stuck`, `iota_rec_at`, `major_to_ctor`, `inst_lparams` |
| `Ccv`, `Rfv`, `Dgen`, `Dread` | `check_constant_val`, `ib_replace_fvars`, `ib_gen_rec_check`, `ib_class_read*` |
| `Crec` | the record of one constant in memory; `CrecMake`: `ib_crec_make`, which writes it |
| `Go`, `Arms` | the recursive part of a walk (`<f>_go`); the cases of a function that branches on the kind of a node |
| `At`, `K`, `KM` | the same at a given layout, call or label; a contract in the form of the knot, `KM` with the layout `M` |
| `Spec`, `Out` | what a function should return, stated apart from its contract; what it hands back |
| `T`, `E`, `X` | at the end of a contract's name: a second form with a fact added; with a fact at entry and exit; its only exit is exhausted |
| `Closed`, `Stated` | no hypothesis about a callee is left; the file with the final `<f>_meets` theorems of a group |
| `Part<n>` | one piece of a composition that is split over files; the number says nothing |
| `f2` | at the end of a theorem's name: about `Text.F2` or `Text.Version14` |

## From an assembly file to its proof

The module often has the file's name. For `lm_get.s`: `Prove/Kept/LmGetC.lean` states the contract `lmGetC`, `Prove/Kept/LmGet.lean` proves
it, and `F2/Prove/Kept/LmGet.lean` (`lm_get_meets_f2`) has the proof for `Text.F2`. In `F2/Compose/Placed3/Part4.lean`, `inf3_lm_get` says that this
program is a part of `Text.Version14`, by `Carry/Tie.lean`; `lmGet_c3` in `F2/Compose/Supply/KnotC3Kept.lean` puts the two together.

In general, search for the file's program `fn.<file>` in `F2/`, `Hand/` and `Prove/`: `fn.abs_range` is in `F2/Prove/Walk/AbsCode.lean`, and
beside it `AbsRange.lean` proves `absRange_meets_code`, and `AbsGo*.lean` its two recursive parts, `abs_go` and `abs_goh`. The theorem names its contract; search for
`def <contract>` to read it. To go on upwards, search `F2/Compose/` for `inf3_<file>`: where it is used, the file gets its place in the whole
program and its callees' contracts are filled in (`har_c3M` in `F2/Compose/Closed/InferBodyM.lean` for `abs_range`, there in the form that its callers ask for). Leave out the files `CutTie*.lean`: they hold one
line for every file and nothing else. `cl_parse` and `cl_fold` share the file `cl_entry.s`; their proofs are in `F2/Walk/`.
