# A guide to the proof folders

**Where to begin.** The theorem of this repository, `Doppio.sound`, rests on one theorem about the checker's assembly.
It is `version29_two_step_own` in `Check/FinalTwoStepOwn.lean` (paths on this page begin under `ConLecheX86/`, but for
the first four folders of the table); its proof is `twoStep_top_of`, in `Hand/Own/TwoStepTop.lean`, applied to four
facts about the text; the fourth, `twoStepF2_A_closed_own`, is what the folders below prove. The statement of the
theorem is `TwoStepOwnVersion29` in `Check/TwoStepVersion29.lean`, built from `Check/TwoStepStatement.lean` and, below
it, `ConLecheStatement/TwoCalls.lean`. It says: when the caller hands over the input and a work region filled with
zero bytes, `cl_parse` returns; when its answer is PARSED and `cl_fold` is then called with the same arguments and the
work region as it was left, `cl_fold` returns; both touch only what they may; and the answer ACCEPT means that
con-leche's pure checker accepts the input at con-leche's own built-in prelude and pin list. What it assumes is
written in it: that Lean is a 64-bit build, that the two are called as the System V convention says, that the input
and the work region lie inside the address space, and that what the two may write, the work region and the stack,
overlaps neither the code nor the input. It says nothing about the other answers. Beside it, `version29_two_step_some`
in `Check/FinalTwoStepSome.lean` says the same at some prelude and some pin list; it follows from the first. The
program is the text `Text.Version29`. No proof here has a hole (`sorry`; one of Kraken's own examples has one, and
nothing uses it); `check.sh` prints the axioms of `Doppio.sound`.

**How the proof is built.** `X86WP/` proves rules for single x86-64 instructions, calls and loops from Kraken's
semantics, and `AsmRead/` turns the `.s` files into Lean terms, the *texts* of `ConLecheX86Text/`. For nearly every
assembly function, `Prove/`, `F2/`, `Plain/` and `Hand/` prove a *contract*, given the contracts of the functions it
calls: the function returns what a Lean function, in most cases one of the *working model*, returns, or it gives up
through one of three exits: reject, decline, or exhausted (it ran out of memory or steps). The working model (`M1/` to
`M6/`, with `Level/`) is con-leche's algorithm on *handles* (offsets of nodes in one memory area, the *arena*) instead
of terms, and its *link* theorems (`M4a/Final.lean`) say that what it accepts, con-leche's pure checker accepts. When
a binder is opened, con-leche numbers the new variable by its depth, the model by how many variables of the same type
are open below it; `Names/` shows that con-leche's answers do not depend on these numbers. `F2/Compose/`, on top of
the lemmas in `Compose/`, puts the contracts together for the whole program, and `Hand/Own/` takes the last steps. The
final theorem has no hypothesis about a function left: what its proof needs of every function is proved. (A few of the
text's functions, `pf_nat` among them, are never reached from the two entries; it says nothing about them.)

**The second try.** Reject and decline end the run. When memory ran out in `cl_fold`, the exit `cl_exhausted` starts
the check of the declarations once more, one time: `cl_again` puts the memory back as the parse left it, and all
declarations are checked again, with the arena emptied more often. A second give-up ends the run, and so does one for
another reason. (The full form of the work region, `Cap16` below, has no second try.) `F2/Again/` proves that
`cl_fold` keeps its contract with the second try (`fold_twice`, and for the whole text `foldWalkF2`; that the memory
is as the parse left it: `retry_DFA`, in `F2/Compose/`). That the second try finds room is not proved.

A comment on a `def` says what the property is, not that it holds. Only a `theorem` or `lemma` is proved.

## The folders

The first four are at the top level, all others under `ConLecheX86/`.

| Folder | What it holds |
|---|---|
| `X86WP/` | rules for instructions, calls, loops and memory; contracts (`Contract.Meets`); the tactic `xstep` |
| `AsmRead/`, `AsmRead.lean` | the command `asm_text`: `.s` files, read by Kraken's parser, become Lean terms |
| `ConLecheX86Text/` | the texts: `S.fn.<file>` is the code of one file of the text `S`, `S.code` all code, `S.rodata` the tables |
| `ConLecheStatement/` | what the final statements are written with: the memory predicates, the placement of a text, the two calls |
| `Check/` | the statements, the condition that a text is closed, `version29_two_step_own` and `version29_two_step_some` |
| `Isa/` | facts about Kraken's step: from a contract to the statement; flags, bits, bytes of the data tables |
| `M1/` | model: the store of nodes, one node per term; `decodeE` reads a handle back as a con-leche term, a variable by its place among those open now (`ctx`) |
| `M2/` | model: results kept from one declaration to the next, and what the flush does to them |
| `M3a/` | model: opening and closing binders (`openH`, `closeH`), substitution walks, application spines, iota reduction, `whnfCore` |
| `M3b/` | model: type inference, projections |
| `M3c/` | model: `whnf` with delta unfolding, definitional equality |
| `M3k/` | model: the reduction state, its memo tables, why a kept result holds whatever variables are open, and the induction over the mutual recursion |
| `M4a/` | model: environment, the check of every kind of declaration but inductive blocks, the fold over all |
| `M4b/` | model: the check and the installation of inductive blocks |
| `M5/` | model: the parser, the map from the input's ids to the places of their values (`RenMap`), and the preparation of the parsed records |
| `Level/` | model: the comparison of universe levels, by a normal form (`form`) and, where that gives none, by a search; the proof that both answer as con-leche does |
| `Names/` | con-leche's own functions: other numbers for the free variables, the same answers (`whnf_ren`, `isDefEqCore_ren`) |
| `M6/` | model: con-leche's built-in terms and its pinned definitions of the `Nat` operations |
| `Plain/` | `ps_plain`, the reader's loops in a second form that takes no notes of level names (`F1`, below): contracts and proofs |
| `Prove/` | contracts of the assembly functions and, for nearly all, their proofs, by function family |
| `Compose/` | lemmas that join the contracts of `Prove/`; `F2/Compose/` builds on them |
| `FlushCone/` | the flush: lemmas for `cap_promote`, which is proved in `F2/FlushCone/`, and for `cap_rehash`, proved in `F2/Flush/`. `cap_flush` is in `F9/` |
| `F2/` | model, contracts, proofs and composition for the checker's own layout of the arena |
| `Hand/` | functions and memo tables that `Text.F2` has not, or not in this form; the last steps to the top |
| `Cap16/` | the contract of `drv_fold`, the loop over the declarations, with its test for a flush; its proof for `Text.Version29`: `F2/Cap16/` |
| `Carry/` | the step from `Text.F2` to `Text.Version29`: for the files that are the same program in both it shows so, each by `rfl`; most proofs about the others speak of `Text.Version29` itself |
| `Pilot/` | the contract of `pilot_nat_add` (its proof for `Text.Version29`: `F2/Pilot/`); natural numbers as lists of 64-bit words (`natOfWords`) |
| `Tactic/` | `xentU2`, a tactic for entailments between memory assertions |

**Three generations of the text.** `Prove/`, `Compose/` and `FlushCone/` see the arena as a list of 64-bit words. They
speak of `Text.Checker3C16`, `Text.Checker5` and of small texts of a few functions each; `Compose/CutTie*.lean` shows
by `rfl` that these hold the same programs. `F2/` sees the arena as a list of 32-bit units, in which an application,
lambda or pi node takes 12 bytes, as in `Text.F2` and `Text.Version29`; it uses from the other three what does not
depend on this difference.

**Inside `F2/`:** `Model*/`, `Store/` the model and the store in 32-bit units; `Prove/` the contracts, in the
subfolders of `Prove/`; `Flush/`, `FlushCone/`, `Cap16/` the flush; `Walk/`, `Entries/` the entries `cl_parse` and
`cl_fold`; `Again/` the second try of `cl_fold`; `Compose/` the whole program (`Placed3/` the place of every file,
`Supply/`, `Values/` and `Closed/` contracts with their callees filled in); `Roots/` lemmas that many of them use.
`Hand/` has the same names for what it adds; its `Memo/` is the table of finished substitutions that is kept from one
call to the next.

## The short names

**Function families.** The structures `All<family>` in `F2/Compose/Fields<family>.lean` list the contracts of the
functions of `F4`, `F5` and `F8`; `F4` has three (`AllF4`, `AllF4b`, `AllF4cLeq`).

| Name | Meaning |
|---|---|
| `F0` | layout of the work region (`entry_layout`), the exits `cl_reject`, `cl_decline`, `cl_exhausted`; `cl_leave` ends the run where there is no second try |
| `F1` | the parser `fr_parse`, for con-leche's prelude and for the input: `ps_`, `pf_`, `pg_`, `pi_`, `pv_` read and check a line (not `pi_residual`: `F7`), `pa_` makes its nodes or its record |
| `Gap` | in `F1`: the ids of a file in any order, with gaps, and of any size. From the first gap on (`ps_id` and `pa_gap` note it), the ids beyond it get their places through a list (`ps_id`; `FarOK`, `pgLineG`). A very long file has no room for the list; its ids have to be smaller than the tables are long |
| `Masks` | in `F1`: the *notes* that `ps_lines` takes while it reads: for each expression and level, which level names it holds. A declaration whose notes show only its own names is not searched for others (`MasksOK`, `OwnNames` in `F2/Prove/F1/MaskNames.lean`). `ps_plain` reads without notes, `ps_pick` chooses between the two, `msk_off` gives the notes up |
| `F2` | as a family: the store, `st_mk_*` find or make a node; folder `Store`. The folder `F2/` is not this family |
| `F3`, `F4` | natural numbers `nat_*`, folder `Nat` (but `nat_op_*`, `nat_shape`: `F9`); universe levels `lvl_*`, folder `Lvl` (`lvl_flat`, `lvl_nf`: two levels compared by a normal form) |
| `F5`, `F5c` | walks over terms: `inst_*` (not `inst_spine`: `F7`), `abs_range`, `lift_loose`, `wscoped`, `has_loose_bvar`; `spine`, `mk_app_n`, `const_*_at`; also the folder `Walk` |
| `Ctx` | in `F2/`: the variables of opened binders, the file `ctx.s`. `ctx_open` makes the variable of a binder, `ctx_close` makes a nest of variables bound again, `ctx_place` tells up to which place of the nest a term holds one. Folders `Ctx`, `Walk` |
| `F6` | the environment: `env_*`, `ovl_*`, `byte_env`; folder `Env` |
| `F7` | reduction, inference, equality: `whnf*`, `infer*`, `defeq*`, `iota_*`, `lazy_delta*`, `struct_*`, `rec_eta_*`, `major_*`, `dom_match*`, `reduce_*`, `lit_*`, `byte_lit`, `proj_field` (folder `Field16`) with `proj_mask` (folder `Mask`; the models of both are in `F2/Models/Head/`), ... `moved` (folder `Moved`) is switched off in this text |
| `Head` | in `F2/`: the *head machine*, the files `wm_run` (with `wm_core`, `wm_proj`, `wm_force`, ...) and `wm_iota`, called by `whnf` and others: it reduces a closed term to its head form with the arguments, the let values and the universe levels in an area beside the term, and puts them in only where a term has to be kept or handed on. (`wm_head` is switched off in this text.) Its model is in `F2/Models/Head/` (`wmRunH`), its contracts are in `F2/Prove/Head/` (`wmRunC`) |
| `UwL` | in `F2/`: `unfold_whnf_c`, which unfolds a definition and goes on to the head form; its limit says down to which rank definitions are unfolded on the way |
| `F8` | kept results and memo tables: `kr_*`, `lm_*`, `pm_*`, `rule_*`, `leqv_*`; folder `Kept`. In that folder of `Hand/F2/Prove/` also `res_mark` and `res_walk` (`ResWalkE`), which mark the terms whose constants are all installed; `names_consts`, which checks a term's level names and constants in one walk; and `names_first`, `names_pass`, `lp_mark`: the questions about level names that the reader's notes leave open, remembered and asked later (folders `NamesFirst`, `NamesPass`, `NamesLater`, `LpMark`). `pm_far` is switched off in this text |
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
| `Strict` | in `F11`: with the flag `strict` set, the model stops when a binder is opened out of order (while others are open at its depth or deeper); the assembly does not ask. That this makes no difference is proved here. (`Strict*` in `F2/Models/` is something else: a short way of `infer` through lambdas) |

**What the names in a contract speak of.**

| Name | Meaning |
|---|---|
| `Env`, `Ovl` | the installed constants; the overlay, which holds the temporary constants of an inductive block |
| `Pins`, `PinTie` | con-leche's pinned definitions of `Nat` operations (in `F9/PinsB`: of `Quot` and the standard axioms); proof that the text's bytes denote those of `Nat` |
| `Fr`, `FrPost` | the front, `fr_main` (in `Hand/Kept/`: the free range, where `Lx`, `Lpu`, ... stand); its result as the starting state of the loop over the declarations |
| `Kept`, `T1` to `T15` | tables of results in memory; most numbers are explained at `RState` in `M3k/Model.lean`. `Kept t s` in a contract is another thing and always holds |
| `Lx`, `Lpu`, `Wsc`, `Llq`, `Pwm`, `Ask` | in `Hand/`: memo tables that stay filled from one call to the next; `Ask` holds the states that the head machine has met before |
| `Mask` | which arguments the value of a structure's field asks for, found once and kept (`proj_mask`); in `Hand/Lp/` and with `Lpu`: a set of level names as bits; in `F1`: the reader's notes of level names |
| `HeadTyRaw`, `Raw` | in `F2/Models/` and `F7/Infer`: the type of a constant, walked as the file has it, its levels still to be put in |
| `KOK`, `KOKL` | the invariant of the reduction state: well-formed store, the constants in memory are con-leche's, every kept result is con-leche's for its key, whatever variables are open; `KOKL` adds table T15 |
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
| `Far`, `Way` | how a search goes on when the places where a key is looked for at first are taken: in a table of results or among the applications (`Far`: `kr_far`, `st_app_far`), among the other terms (`Way`: `st_gen_fix`). In `F1/Gap`, `Far` is an id whose place stands in the list |
| `Edges`, `edge_<f>__<g>` | one lemma per call: the contract of `g` fits the hypothesis of the theorem about `f` |
| `C` | a contract: `lmGetC` is the contract of `lm_get` |
| `H` | a model function on handles: `whnfBodyH` |
| `C3`, `_c3` | the whole program: `Text.Version29` in `F2/`, `Text.Checker5` in `Compose/`; a contract at it. In `CutTie*.lean` it only marks an equality of programs by `rfl` |
| `C16`, `Cap16` | the form with the smaller work region, in which the arena's scratch part is flushed behind a declaration when it, or a table, is filled to its mark. Only for the largest regions the full form is used, which never flushes |
| `M` | the layout of the work region is a parameter `M : LMap` (the full one or the small one): `WholeM` |
| `2` | the store in 32-bit units: `WF2`, `StoreImgOK2`; the model functions and theorems copied to it end in `F2`. Commands make the copies (`run_cmd`, in `F2/Model2/`, `Hand/F2/Model2/` and `F2/Copies/`), so a search finds the original only: `wmRunHF2` is the copy of `wmRunH` |
| `R` | in `Hand/`: the model whose check of a term's constants also marks the nodes it has passed (`resMarkH`) |
| `Of`, `Dis` | a theorem that builds something from its parts (`allF5_of`), or the end of a function's name (`PartsOf`: `ib_iota_parts_of`); another module's hypotheses discharged |
| `Bi`, `B3`, `Lp`, `Cr`, `Uc` | `bi_init`, `b3_and_pin_ok` (a function of earlier texts), `all_lparams_defined`, `consts_resolve`, `unres_class` |
| `Wc`, `Ds`, `Ira`, `M2c`, `ILP` | in `F7` and `F5c`: `whnf_core`, `defeq_stuck`, `iota_rec_at`, `major_to_ctor`, `inst_lparams` |
| `Cl`, `Wn` | in `F2/Prove/Walk/`: the walk of `ctx_close` (`ctx_go`); the substitution walk `inst_rev_go_n`, which keeps its answers under its own number |
| `Ccv`, `Rfv`, `Dgen`, `Dread` | `check_constant_val`, `ib_replace_fvars`, `ib_gen_rec_check`, `ib_class_read*` |
| `Crec` | the record of one constant in memory; `CrecMake`: `ib_crec_make`, which writes it |
| `Go`, `Arms` | the recursive part of a walk (`<f>_go`); the cases of a function that branches on the kind of a node |
| `At`, `K`, `KM` | the same at a given layout, call or label; a contract in the form of the knot, `KM` with the layout `M` |
| `Spec`, `Out` | what a function should return, stated apart from its contract; what it hands back |
| `T`, `E`, `X` | at the end of a contract's name: a second form with a fact added; with a fact at entry and exit; its only exit is exhausted |
| `Again`, `Retry`, `Restart`, `Unresolve` | the second try of `cl_fold` (above); the state put back; what the first try noted in the parse's nodes taken out again |
| `SecondRun` | says of which of the two tries a statement speaks |
| `DivWords` | long division, one 64-bit word at a time (`nat_divmod`) |
| `Text` | at the end of a module's name, in most cases: the part that names the program text |
| `Closed`, `Stated` | no hypothesis about a callee is left; the file with the final `<f>_meets` theorems of a group |
| `Part<n>` | one piece of a composition that is split over files; the number says nothing |
| `f2` | at the end of a theorem's name: about `Text.F2` or `Text.Version29` |

## From an assembly file to its proof

The module often has the file's name. For `lm_get.s`: `Prove/Kept/LmGetC.lean` states the contract `lmGetC`,
`Prove/Kept/LmGet.lean` proves it, and `F2/Prove/Kept/LmGet.lean` (`lm_get_meets_f2`) has the proof for `Text.F2`. In
`F2/Compose/Placed3/Part4.lean`, `inf3_lm_get` says that this program is a part of `Text.Version29`, by
`Carry/Tie.lean`; `lmGet_c3` in `F2/Compose/Supply/KnotC3Kept.lean` puts the two together.

In general, search for the file's program `fn.<file>` in `F2/`, `Hand/` and `Prove/`: `fn.abs_range` is in
`F2/Prove/Walk/AbsCodeText.lean`, and beside it `AbsRange.lean` proves `absRange_meets_code`, and `AbsGo*.lean` its
two recursive parts, `abs_go` and `abs_goh`. The theorem names its contract; search for `def <contract>` to read it.
To go on upwards, search `F2/Compose/` for `inf3_<file>`: where it is used, the file gets its place in the whole
program and its callees' contracts are filled in (for `abs_range` by `close_tele_general_TM` in
`F2/Compose/Closed/NestHctM.lean`, with `absRange_native` from `F2/Compose/Supply/Abs.lean`, in the form that its
caller `ib_close_tele` asks for). Leave out the files `CutTie*.lean` and the folder `F2/Copies/`: they only list names
of files. A few files have another name in the place of `inf3_<file>`, such as `inf_cap_flush`. A file that is only
the rest of another function has no contract of its own: `st_app_far` is proved as a part of `st_mk_app`. `cl_parse`
and `cl_fold` share the file `cl_entry.s`; the proof of `cl_parse` is in `F2/Walk/`, that of `cl_fold` in `F2/Again/`,
on top of `F2/Walk/`. To see what uses a theorem, search for its name; the paths meet in `twoStepF2_A_closed_own`, in
`F2/Compose/Supply/`.
