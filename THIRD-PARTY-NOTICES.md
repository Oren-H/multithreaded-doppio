# Third-party material in this repository

Six public projects are used here. This page says what of each is in the repository as a file, and what is only
fetched or built.

| Project | What is here | Licence |
|---|---|---|
| con-leche (https://github.com/leanprover/con-leche), commit `e3f386afa3429c9cae6e8f1280710eb23a120683` | its tables of pinned definitions, as data lines of the assembly file `checker/asm/pn_data.s`, and so in the binary `checker/bin/leap` and in its bytes as Lean data (`Leap/Bytes/Binary/`). **Text:** parts of the proof of the checker are derived from it: 122 Lean files hold parts of its Lean text, changed, and ten more follow it in part; they are named below. The library as a whole is fetched by Lake and is not in the repository | Apache License 2.0, `LICENSES/con-leche-LICENSE` |
| con-ron (https://github.com/leanprover/con-ron), commit `27711c4d1d27fbde2db91f499705f6bb8f504dde` | parts of the proof of the checker are derived from it, in 132 Lean files; 106 of these hold parts of its text, changed. All are named below | Apache License 2.0, `LICENSES/con-ron-LICENSE` |
| con-agua (https://github.com/leanprover/con-agua), commit `1dece27ea7fc485b4aa679bd5d4b24e2f224f69c` | one Lean file of the proof of the checker, `ConLecheX86/Prove/Store/Views.lean`, says in a line at its head that it follows it in part; no passage of it was found there or in another file | Apache License 2.0, `LICENSES/con-agua-LICENSE` |
| Batteries (https://github.com/leanprover-community/batteries), commit `b4b25a3886a16daacaf6615c2eea7170a6e8f458` | three Lean files of the proof of the checker hold lemmas or a definition taken over from it, changed; each names it in a line at its head: `ConLecheX86/Prove/Pins/IdnameLemmas.lean` and `ConLecheX86/F2/Prove/PinsC16/IdnameLemmas.lean` from `Batteries/Data/String/Lemmas.lean` (Copyright (c) 2023 Bulhwi Cha; authors Bulhwi Cha, Mario Carneiro), `ConLecheX86/Prove/F11/Drv/CheckBlockModel.lean` from `Batteries/Data/List/Basic.lean` (Copyright (c) 2016 Microsoft Corporation; author Leonardo de Moura). The library itself is not used | Apache License 2.0, `LICENSES/Batteries-LICENSE` |
| Kraken (https://github.com/AeneasVerif/kraken), commit `f354d1e3462ad3c6d4c8a66fa336ea7d6ed831e0` | a copy of the commit, `kraken/f354d1e3/`: all its 327 files, as its authors publish them. Nothing is changed. Seven more files hold parts of its text, and each names it: `ConLecheStatement/KrakenWP/Host.lean` and `Infix.lean`, definitions that Kraken had at its earlier commit `5d7685b828054c8e13c46061889c62ba64091da6` and has taken out since; `X86WP/Policy.lean`, `Leap/Safe/Tactic.lean`, `Leap/Safe/Step.lean`, `ConLecheX86/Isa/DomKeep.lean` and `ConLecheStatement/TwoCalls.lean`, changed | MIT License, Copyright (c) 2026 AeneasVerif, `LICENSES/Kraken-LICENSE` |
| Lean 4 (https://github.com/leanprover/lean4), release v4.37.0 | nothing; elan installs it | Apache License 2.0, `LICENSES/Lean-LICENSE` |

## The proof of the checker is in part derived from con-leche and con-ron

The proof of the checker, the folder `ConLecheX86/`, restates definitions, statements and proofs of con-leche and of
con-ron in many places, most of them for terms that lie in the program's memory: above all in its folders `M1/` to
`M6/` (most of it in `M4b/`), `Level/` and `F2/Models/`, and in parts of `F2/Prove/`, `Hand/` and `Prove/`; outside
this folder one file, `Leap/Model.lean`, holds a few such lines. So this folder is in part derived from these two
projects. Both are under the Apache License 2.0; the licences are `LICENSES/con-leche-LICENSE` and
`LICENSES/con-ron-LICENSE`.

The lists below name the files in which such text was found, or which say that they follow one of the two. A file is
listed when at least one of the searches found in it a definition, a theorem or a proof of that project, the same or
followed step by step, or eight lines of its text, or when its own comment said that it was copied, ported or
transcribed; a general lemma counts only when eight lines of the project's text stand in it; tables and single runs of
three to seven equal lines are not counted. The files were found by searches with several programs, and a list may not
be complete.

Each listed file has a line at its head: "Holds text of ..., changed" where passages of the project stand in it, word
for word or with other names, and "Follows ... in part" where no whole passage was found. con-ron is itself made after
con-leche, so a definition can stand in both lists. The last column says roughly which share of our file agrees with
the project's text, names apart.

### con-leche: 132 files

122 of them hold definitions, theorems or proofs of con-leche, as they are at the commit above or were at an earlier
one, changed to fit. The second column is con-leche's file, under `ConLeche/`, or `Setlec/` as the folder was called
at first.

28 of these files are in `ConLecheX86/M4b/`. In 12 files the share is a half or more, in 74 under a tenth.

| Our file | con-leche's file | What our file holds of it, changed | Share of our file |
|---|---|---|---|
| `ConLecheX86/Compose/Bridge/InstallQuotWhole.lean` | `Verify/PinRen` | one definition or theorem | about 10% |
| `ConLecheX86/F2/Models/AliasBlk.lean` | `Cached/IndPositivity` | one definition or theorem | under 5% |
| `ConLecheX86/F2/Models/AliasCtor.lean` | `Cached/IndBlock` | two definitions or theorems | about 5% |
| `ConLecheX86/F2/Models/AliasRec.lean` | `Kernel/Inductives/RecCheck` | two definitions or theorems | about 5% |
| `ConLecheX86/F2/Models/BlockOnce.lean` | `Kernel/Inductives/BlockInstall` | one definition, followed step by step | under 5% |
| `ConLecheX86/F2/Models/DefeqG.lean` | `Cached/CoreC` | five definitions or theorems | about 50% |
| `ConLecheX86/F2/Models/Fused.lean` | `Cached/CoreC` | two definitions or theorems | about 35% |
| `ConLecheX86/F2/Models/Head/Bodies14.lean` | `Cached/CoreC` | one definition or theorem | about 25% |
| `ConLecheX86/F2/Models/Head/LazyBodyH.lean` | `Kernel/Core` | two definitions or theorems | about 45% |
| `ConLecheX86/F2/Models/Head/LazyH.lean` | `Cached/CoreC` | lines of the loop that unfolds definitions, for terms in memory | about 15% |
| `ConLecheX86/F2/Models/Head/Order.lean` | `Kernel/CoreOrder` | the order on computations and its proofs, for another kind of computation | about 55% |
| `ConLecheX86/F2/Models/Head/StepU.lean` | `Cached/CoreC` | one definition or theorem | about 75% |
| `ConLecheX86/F2/Models/Head/Steps.lean` | `Verify/BetaSpine` | two definitions or theorems | about 10% |
| `ConLecheX86/F2/Models/LamWanted.lean` | `Cached/CoreC` | one definition, followed step by step | about 10% |
| `ConLecheX86/F2/Models/LamWantedPure.lean` | `Verify/Inductives/TargetAuxFire` | lines of a proof by cases | small |
| `ConLecheX86/F2/Models/PropIrrel.lean` | `Cached/CoreC` | one definition, followed step by step | about 65% |
| `ConLecheX86/F2/Models/Strict.lean` | `Verify/BinderLoop` | two definitions or theorems | about 15% |
| `ConLecheX86/F2/Models/StrictLink.lean` | `Verify/Inductives/TargetAuxFire` | passages of proofs or definitions | about 5% |
| `ConLecheX86/F2/Prove/F10/PrepRFC16.lean` | `Verify/Inductives/NestScope` | one general lemma, 9 lines | under 5% |
| `ConLecheX86/F2/Prove/F11/DmatchLvls.lean` | `Verify/Cached/BridgeCS4` | one general lemma, 9 lines | about 5% |
| `ConLecheX86/F2/Prove/F11/Drv/CheckBlockSpec.lean` | `Cached/CheckerC` | one definition, up to its last two steps | about 5% |
| `ConLecheX86/F2/Prove/F11/G4/Part144/RecTysOk.lean` | `Cached/IndRec` | one definition or theorem | under 5% |
| `ConLecheX86/F2/Prove/F11/LargeElim.lean` | `Kernel/Inductives/BlockRec` | one definition or theorem | under 5% |
| `ConLecheX86/F2/Prove/F11/Tbl/BtTabLive.lean` | `Verify/Inductives/BlockShapeInv` | one definition or theorem | about 5% |
| `ConLecheX86/F2/Prove/F7/Lazy.lean` | `Cached/CoreC` | passages of proofs or definitions | under 5% |
| `ConLecheX86/Hand/Link/ProjLazy.lean` | `Setlec/Model/NatOps` | one definition or theorem | under 5% |
| `ConLecheX86/Hand/LlqReplay.lean` | `Verify/Cached/BridgeCS4` | one general lemma, 9 lines | under 5% |
| `ConLecheX86/Hand/Model/ProjLazy.lean` | `Cached/CoreC` | one definition or theorem | about 10% |
| `ConLecheX86/Level/Core.lean` | `Kernel/Level` | seven definitions or theorems | about 75% |
| `ConLecheX86/Level/Sound.lean` | `Verify/Level` | 12 definitions or theorems | about 95% |
| `ConLecheX86/M2/Defs.lean` | `Kernel/CoreDefs` | one definition under another name | about 30% |
| `ConLecheX86/M2/ExtKeep.lean` | `Verify/EnvExt` | seven definitions or theorems | about 35% |
| `ConLecheX86/M2/KindHeadTabs.lean` | `Verify/Inductives/DirectInv` | one theorem with its proof, its conclusion made stronger | about 20% |
| `ConLecheX86/M2/KindRun.lean` | `Verify/Cached/PureRun` | one definition or theorem | about 65% |
| `ConLecheX86/M2/Resolves.lean` | `Kernel/CoreDefs` | one definition, clause for clause, with one name more | about 30% |
| `ConLecheX86/M3a/AbstractLink.lean` | `Verify/AbstractRange` | one definition or theorem | under 5% |
| `ConLecheX86/M3a/Iota.lean` | `Cached/CoreC` | 15 definitions or theorems | about 40% |
| `ConLecheX86/M3a/IotaPartsLink.lean` | `Verify/Cached/DiscC3` | three definitions or theorems | under 5% |
| `ConLecheX86/M3a/IotaRecLink.lean` | `Verify/Cached/DiscC3` | two definitions or theorems | under 5% |
| `ConLecheX86/M3a/LiftLink.lean` | `Verify/Cached/BlockPushes` | one definition or theorem | under 5% |
| `ConLecheX86/M3a/RedBase.lean` | `Cached/CoreC` | two definitions or theorems | under 5% |
| `ConLecheX86/M3a/Shared.lean` | `Cached/CoreC` | four functions, branch for branch, for terms in memory | about 25% |
| `ConLecheX86/M3a/SharedLink.lean` | `Verify/Inductives/NestScope` | one general lemma, 16 lines | under 5% |
| `ConLecheX86/M3a/Spine.lean` | `Cached/ExprOpsC` | six definitions or theorems | small |
| `ConLecheX86/M3a/WhnfCore.lean` | `Cached/CoreC` | three functions, branch for branch, for terms in memory | about 40% |
| `ConLecheX86/M3a/WhnfCoreLink.lean` | `Verify/Cached/DiscC4` | one definition or theorem | under 5% |
| `ConLecheX86/M3b/Infer.lean` | `Cached/CoreC` | transcribed step for step, for terms in memory | about 45% |
| `ConLecheX86/M3b/Leaves.lean` | `Verify/Frontend/Olean/Reads` | one general lemma, 11 lines | under 5% |
| `ConLecheX86/M3b/ProjGuard.lean` | `Cached/ExprOpsC` | four definitions or theorems | about 20% |
| `ConLecheX86/M3b/ProjLemmas.lean` | `Verify/Inductives/NestScope` | one general lemma, 16 lines | under 5% |
| `ConLecheX86/M3c/Defeq.lean` | `Cached/CoreC` | transcribed step for step, for terms in memory | about 65% |
| `ConLecheX86/M3c/DefeqRead.lean` | `Kernel/CoreDefs` | ten definitions or theorems | about 45% |
| `ConLecheX86/M3c/Link/Certs.lean` | `Verify/Cached/DiscC2` | eight theorems copied from it | about 10% |
| `ConLecheX86/M3c/Link/Whnf.lean` | `Kernel/Core` | two definitions or theorems | about 10% |
| `ConLecheX86/M3c/PropPW.lean` | `Kernel/PropRead` | one definition or theorem | about 5% |
| `ConLecheX86/M3c/Whnf.lean` | `Cached/StateC` | four definitions or theorems | about 30% |
| `ConLecheX86/M3k/Model.lean` | `Kernel/Level` | two definitions or theorems | under 5% |
| `ConLecheX86/M3k/Spec.lean` | `Verify/Cached/Grind` | one definition or theorem | about 5% |
| `ConLecheX86/M4a/BlockRes.lean` | `Verify/Inductives/BlockShapeInv` | four definitions or theorems | about 30% |
| `ConLecheX86/M4a/Env.lean` | `Kernel/Env` | three definitions or theorems | about 15% |
| `ConLecheX86/M4a/Front.lean` | `Semantics/DeclWF` | one definition or theorem | about 10% |
| `ConLecheX86/M4a/NatPins.lean` | `Cached/Needs` | three definitions or theorems | under 5% |
| `ConLecheX86/M4a/NatPinsLink.lean` | `Semantics/Bridge/DeclRun` | three definitions or theorems | under 5% |
| `ConLecheX86/M4a/Pinned.lean` | `Kernel/Basis` | three definitions or theorems | about 5% |
| `ConLecheX86/M4a/PinnedLink.lean` | `Kernel/CoreDefs` | five checks restated | small |
| `ConLecheX86/M4a/Walks.lean` | `Kernel/Level` | one definition or theorem | under 5% |
| `ConLecheX86/M4a/WalksLink.lean` | `Kernel/CheckerBase` | one definition or theorem | under 5% |
| `ConLecheX86/M4b/Base.lean` | `Cached/StateC` | two definitions or theorems | about 5% |
| `ConLecheX86/M4b/BlockInstall.lean` | `Cached/IndBlock` | 12 definitions or theorems | about 50% |
| `ConLecheX86/M4b/BlockRec.lean` | `Kernel/Inductives/BlockRec` | one definition | about 55% |
| `ConLecheX86/M4b/BlockShape.lean` | `Kernel/Inductives/BlockShape` | eight definitions or theorems | about 30% |
| `ConLecheX86/M4b/BlockTail.lean` | `Cached/CheckerC` | three definitions or theorems | about 15% |
| `ConLecheX86/M4b/ClassRead.lean` | `Cached/IndBlock` | two definitions or theorems | about 15% |
| `ConLecheX86/M4b/GenRec.lean` | `Kernel/Inductives/GenRec` | 19 definitions or theorems | about 40% |
| `ConLecheX86/M4b/Install.lean` | `Kernel/Install` | two definitions or theorems | about 25% |
| `ConLecheX86/M4b/IotaRead.lean` | `Kernel/Core` | five definitions or theorems | about 5% |
| `ConLecheX86/M4b/Positivity.lean` | `Kernel/Inductives/Positivity` | 12 definitions or theorems | about 10% |
| `ConLecheX86/M4b/Proof/BlockInstall.lean` | `Verify/Cached/BlockRunC` | proofs modelled on it | under 5% |
| `ConLecheX86/M4b/Proof/BlockShape.lean` | `Kernel/Inductives/BlockShape` | passages of proofs or definitions | under 5% |
| `ConLecheX86/M4b/Proof/ClassRead.lean` | `Verify/ConstsBound` | one proof copied from it | about 5% |
| `ConLecheX86/M4b/Proof/GenRec.lean` | `Verify/Cached/GenRecC` | proofs modelled on it | under 5% |
| `ConLecheX86/M4b/Proof/Install.lean` | `Kernel/Inductives/BlockInstall` | one definition, followed step by step | under 5% |
| `ConLecheX86/M4b/Proof/IotaRead.lean` | `Kernel/Inductives/IotaEq` | one definition or theorem | under 5% |
| `ConLecheX86/M4b/Proof/PosWalks.lean` | `Kernel/Inductives/Positivity` | one definition or theorem | under 5% |
| `ConLecheX86/M4b/Proof/Positivity.lean` | `Verify/Cached/NestPosC` | proofs modelled on it | under 5% |
| `ConLecheX86/M4b/Proof/RecCheck.lean` | `Kernel/ExprOps` | passages of proofs or definitions | small |
| `ConLecheX86/M4b/Proof/ResShape.lean` | `Verify/Inductives/GenRecRun` | one definition or theorem | about 15% |
| `ConLecheX86/M4b/Proof/StructParts.lean` | `Kernel/ExprOps` | passages of proofs or definitions | small |
| `ConLecheX86/M4b/RecCheck.lean` | `Kernel/Inductives/RecCheck` | seven definitions or theorems | about 25% |
| `ConLecheX86/M4b/Route.lean` | `Kernel/Env` | one definition or theorem | about 20% |
| `ConLecheX86/M4b/Shim.lean` | `Kernel/Env` | five definitions or theorems | about 5% |
| `ConLecheX86/M4b/StreamRecs.lean` | `Kernel/Inductives/StreamRecs` | nine definitions or theorems | about 40% |
| `ConLecheX86/M4b/StructInstall.lean` | `Cached/IndBlock` | three definitions or theorems | about 75% |
| `ConLecheX86/M4b/StructParts.lean` | `Kernel/Inductives/StructParts` | five definitions or theorems | about 10% |
| `ConLecheX86/M4b/SumInstall.lean` | `Cached/IndBlock` | three definitions or theorems | about 55% |
| `ConLecheX86/M5/LinkInd.lean` | `Verify/Frontend/Olean/GroupSame` | two definitions or theorems | about 5% |
| `ConLecheX86/M5/Parse.lean` | `Frontend/ExportC` | passages of proofs or definitions | about 10% |
| `ConLecheX86/M5/Prep.lean` | `Frontend/NatOpGround` | four definitions or theorems | about 25% |
| `ConLecheX86/M5/PrepLink.lean` | `Model/Inductives/GenRuleSyn` | one definition or theorem | under 5% |
| `ConLecheX86/M6/PinsScan.lean` | `PinGen/Dump` | one definition or theorem | about 5% |
| `ConLecheX86/Prove/F1/Canon.lean` | `Verify/Frontend/FalseLines` | two definitions or theorems | about 10% |
| `ConLecheX86/Prove/F1/LineSchema.lean` | `Verify/Scan/Schema` | adapted from it | about 60% |
| `ConLecheX86/Prove/F1/PgMetaRun.lean` | `Verify/Scan/Proof/Objects` | three definitions or theorems | under 5% |
| `ConLecheX86/Prove/F1/PgSpec.lean` | `Frontend/Scan/Equiv` | two definitions or theorems | under 5% |
| `ConLecheX86/Prove/F10/HoistPureC16.lean` | `Frontend/NatOpGround` | passages of proofs or definitions | about 10% |
| `ConLecheX86/Prove/F11/Blk/CtorGroupsC.lean` | `Kernel/Inductives/Positivity` | one definition or theorem | under 5% |
| `ConLecheX86/Prove/F11/DreadRecords.lean` | `Verify/Inductives/GenRecScoped` | one definition or theorem | under 5% |
| `ConLecheX86/Prove/F11/DreadSlotsModel.lean` | `Verify/Inductives/GenRecScoped` | one definition or theorem | under 5% |
| `ConLecheX86/Prove/F11/Drv/CheckBlockSpec.lean` | `Cached/CheckerC` | one definition, up to its last two steps | about 5% |
| `ConLecheX86/Prove/F11/Drv/PassFreezeModel.lean` | `Verify/Inductives/GenRecScoped` | one definition or theorem | about 15% |
| `ConLecheX86/Prove/F11/G4/FeRBase.lean` | `Kernel/Inductives/RecCheck` | one definition or theorem | under 5% |
| `ConLecheX86/Prove/F11/G4/P4BlockModel.lean` | `Verify/Inductives/GenRecScoped` | one definition or theorem | under 5% |
| `ConLecheX86/Prove/F11/G4/Part144/MtModel.lean` | `Verify/Inductives/ClassGenMinorSyn` | one definition or theorem | about 15% |
| `ConLecheX86/Prove/F11/G4T/MinorSlotSpec.lean` | `Kernel/Inductives/GenRec` | passages of proofs or definitions | small |
| `ConLecheX86/Prove/F11/LeafForm.lean` | `Cached/IndBlock` | one definition or theorem | under 5% |
| `ConLecheX86/Prove/F11/Tbl/BtTabLive.lean` | `Verify/Inductives/BlockShapeInv` | one definition or theorem | about 10% |
| `ConLecheX86/Prove/F9/DeclStepNames.lean` | `Verify/Frontend/Olean/Reads` | one definition or theorem | under 5% |
| `ConLecheX86/Prove/F9/PinListLink.lean` | `Kernel/Basis` | one definition or theorem | under 5% |
| `ConLecheX86/Prove/F9/PinsB/Iface.lean` | `Verify/Frontend/Olean/Reads` | one general lemma, 8 lines | about 5% |
| `ConLecheX86/Prove/Nat/NatNode.lean` | `Cached/StateC` | two definitions or theorems | about 25% |
| `ConLecheX86/Prove/Pins/NatLemmas.lean` | `Verify/Scan/Proof/Scalars` | one definition or theorem | about 10% |
| `Leap/Model.lean` | `Verify/IsModelRecords` | passages of proofs or definitions | about 10% |

The other ten follow con-leche in part: their own comments said that they were ported or transcribed from it and no
whole passage was found, or the readers did not agree whether its text stands in them:
`ConLecheX86/F2/Prove/F9/PinsB/LitShapePins.lean`, `ConLecheX86/M3a/IotaLinkMajor.lean`,
`ConLecheX86/M3a/IotaLinkShared.lean`, `ConLecheX86/M3c/Link/Readers.lean`, `ConLecheX86/M3k/Levels.lean`,
`ConLecheX86/M4a/Arms.lean`, `ConLecheX86/M4a/Top.lean`, `ConLecheX86/M6/PinsLink.lean`,
`ConLecheX86/Prove/F11/DgenSpine.lean`, `ConLecheX86/Prove/F9/PinView.lean`.

### con-ron: 132 files

106 of them hold definitions, theorems or proofs of con-ron, changed or word for word. The second column is con-ron's
file, under `proof/ConRon/`.

47 of these files are in `ConLecheX86/M4b/`. In 27 files the share is a half or more, in 40 under a tenth.

| Our file | con-ron's file | What our file holds of it, changed | Share of our file |
|---|---|---|---|
| `ConLecheX86/Compose/Bridge/FormerShape.lean` | `Bridge/Pers` | one general lemma, 11 lines | about 5% |
| `ConLecheX86/F2/Models/AliasBlk.lean` | `Bridge/Inductives/BlockShape` | eight definitions or theorems | about 90% |
| `ConLecheX86/F2/Models/AliasCtor.lean` | `Bridge/Inductives/SumInstall` | four definitions or theorems | about 65% |
| `ConLecheX86/F2/Models/AliasRec.lean` | `Bridge/Inductives/RecCheck` | six definitions or theorems | about 70% |
| `ConLecheX86/F2/Models/BlockOnce.lean` | `Bridge/Inductives/BlockTail` | one definition or theorem | about 55% |
| `ConLecheX86/F2/Prove/F11/Blk/ReadBlockLps.lean` | `Bridge/Pers` | one general lemma, 11 lines | about 10% |
| `ConLecheX86/F2/Prove/F11/Blk/ReadBlockModel2.lean` | `Bridge/Pers` | one general lemma, 11 lines | under 5% |
| `ConLecheX86/F2/Prove/F11/DgenModel.lean` | `Bridge/Pers` | two general lemmas, 15 lines | about 10% |
| `ConLecheX86/F2/Prove/F11/Drv/CheckBlockOvl.lean` | `Bridge/Pers` | one general lemma, 11 lines | about 10% |
| `ConLecheX86/F2/Prove/F11/Drv/CheckBlockSpec.lean` | `Arena/Inductives/BlockTail` | one definition, up to its last two steps | about 5% |
| `ConLecheX86/F2/Prove/F11/Drv/PassCallees.lean` | `Arena/Inductives/BlockInstall` | one definition, without its first line | about 25% |
| `ConLecheX86/F2/Prove/F11/Drv/ReduceMembersBase.lean` | `Bridge/Pers` | one general lemma, 11 lines | under 5% |
| `ConLecheX86/F2/Prove/F11/G2/Tele.lean` | `Bridge/Pers` | one general lemma, 11 lines | under 5% |
| `ConLecheX86/F2/Prove/F11/G4/FireLem151.lean` | `Bridge/Pers` | one general lemma, 11 lines | under 5% |
| `ConLecheX86/F2/Prove/F11/G4/P2Spec.lean` | `Arena/Inductives/GenRec` | one definition, without its first line | about 20% |
| `ConLecheX86/F2/Prove/F11/G4/P6Model.lean` | `Arena/Inductives/GenRec` | two definitions or theorems | about 25% |
| `ConLecheX86/F2/Prove/F11/G4/Part144/RecTysOk.lean` | `Arena/Inductives/GenRec` | one definition or theorem | under 5% |
| `ConLecheX86/F2/Prove/F11/G4T/MajorOfCuts.lean` | `Arena/Inductives/RecCheck` | one definition or theorem | about 15% |
| `ConLecheX86/F2/Prove/F11/LargeElim.lean` | `Arena/Inductives/BlockRec` | one definition | under 5% |
| `ConLecheX86/F2/Prove/F11/NestN/NctxForms.lean` | `Arena/Inductives/BlockInstall` | one definition, without its first line | about 5% |
| `ConLecheX86/F2/Prove/F11/NestN/NctxModel.lean` | `Arena/Inductives/BlockInstall` | one record | about 15% |
| `ConLecheX86/F2/Prove/F11/NestN/NctxRes158.lean` | `Bridge/Pers` | one general lemma, 11 lines | about 5% |
| `ConLecheX86/F2/Prove/F11/Tbl/CtModel.lean` | `Arena/Inductives/StructInstall` | one definition or theorem | about 15% |
| `ConLecheX86/F2/Prove/F11/TpdModel.lean` | `Arena/Inductives/RecCheck` | one definition or theorem | about 25% |
| `ConLecheX86/F2/Prove/PinsC16/IdnameLemmas.lean` | `Refine2/Frontend/Olean/Version` | two definitions or theorems | about 20% |
| `ConLecheX86/M1/LinkBase.lean` | `Arena/Denote` | two definitions or theorems | under 5% |
| `ConLecheX86/M3a/IotaRead.lean` | `Arena/Monad` | passages of proofs or definitions | about 20% |
| `ConLecheX86/M3a/WhnfCoreLink.lean` | `Bridge/Core/Walks/BetaSpine` | one definition or theorem | about 5% |
| `ConLecheX86/M3b/Infer.lean` | `Arena/Core` | passages of proofs or definitions | under 5% |
| `ConLecheX86/M3b/InferPure.lean` | `Bridge/Core/Arms/Infer` | one definition or theorem | about 25% |
| `ConLecheX86/M3b/SpineLemmas.lean` | `Bridge/Core/Walks/InferSpine` | passages of proofs or definitions | about 10% |
| `ConLecheX86/M3c/Defeq.lean` | `Arena/Core` | passages of proofs or definitions | about 15% |
| `ConLecheX86/M3k/Spec.lean` | `Bridge/Core/Knot` | two definitions or theorems | about 5% |
| `ConLecheX86/M3k/Triple.lean` | `Bridge/Core/Memo` | passages of proofs or definitions | about 30% |
| `ConLecheX86/M4b/Base.lean` | `Arena/Monad` | three definitions or theorems | about 10% |
| `ConLecheX86/M4b/BlockInstall.lean` | `Arena/Inductives/BlockInstall` | 16 definitions or theorems | about 90% |
| `ConLecheX86/M4b/BlockRec.lean` | `Arena/Inductives/BlockRec` | one definition or theorem | about 75% |
| `ConLecheX86/M4b/BlockShape.lean` | `Arena/Inductives/BlockShape` | 18 definitions or theorems | about 75% |
| `ConLecheX86/M4b/BlockTail.lean` | `Arena/Inductives/BlockTail` | nine definitions or theorems | about 80% |
| `ConLecheX86/M4b/ClassRead.lean` | `Arena/Inductives/ClassRead` | six definitions or theorems | about 80% |
| `ConLecheX86/M4b/FieldTele.lean` | `Arena/Inductives/FieldTele` | one definition or theorem | about 80% |
| `ConLecheX86/M4b/GenRec.lean` | `Arena/Inductives/GenRec` | 29 definitions or theorems | about 85% |
| `ConLecheX86/M4b/Install.lean` | `Arena/Install` | six definitions or theorems | about 80% |
| `ConLecheX86/M4b/IotaRead.lean` | `Arena/Inductives/IotaRead` | 25 definitions or theorems | about 95% |
| `ConLecheX86/M4b/Positivity.lean` | `Arena/Inductives/Positivity` | 37 definitions or theorems | about 80% |
| `ConLecheX86/M4b/Proof/BlockInstall.lean` | `Bridge/Inductives/BlockInstall` | 17 definitions or theorems | about 35% |
| `ConLecheX86/M4b/Proof/BlockRec.lean` | `Bridge/Inductives/Records` | five definitions or theorems | about 65% |
| `ConLecheX86/M4b/Proof/BlockShape.lean` | `Bridge/Inductives/BlockShape` | 55 definitions or theorems | about 70% |
| `ConLecheX86/M4b/Proof/BlockTail.lean` | `Bridge/Inductives/BlockTail` | 17 definitions or theorems | about 35% |
| `ConLecheX86/M4b/Proof/ClassRead.lean` | `Bridge/Inductives/ClassRead` | 34 definitions or theorems | about 45% |
| `ConLecheX86/M4b/Proof/Compat.lean` | `Arena/Frontend/Readback` | five definitions or theorems | about 35% |
| `ConLecheX86/M4b/Proof/Decl.lean` | `Bridge/Inductives/Decl` | two definitions or theorems | about 20% |
| `ConLecheX86/M4b/Proof/Facts/Decode.lean` | `Bridge/Grind` | 19 definitions or theorems | about 25% |
| `ConLecheX86/M4b/Proof/Facts/Env.lean` | `Bridge/Checker/Inv` | two definitions or theorems | about 5% |
| `ConLecheX86/M4b/Proof/Facts/ExprOps.lean` | `Bridge/Pers` | four definitions or theorems | about 5% |
| `ConLecheX86/M4b/Proof/Facts/Knot.lean` | `Bridge/Inductives/Rel` | two definitions or theorems | about 25% |
| `ConLecheX86/M4b/Proof/Facts/Rel.lean` | `Bridge/Inductives/Rel` | ten definitions or theorems | about 35% |
| `ConLecheX86/M4b/Proof/Facts/Run.lean` | `Bridge/Inductives/Run` | ten definitions or theorems | about 35% |
| `ConLecheX86/M4b/Proof/Facts/Specs.lean` | `Bridge/Checker/Basis` | seven definitions or theorems | about 10% |
| `ConLecheX86/M4b/Proof/FieldTele.lean` | `Bridge/Inductives/FieldTele` | passages of proofs or definitions | about 20% |
| `ConLecheX86/M4b/Proof/Frame.lean` | `Bridge/Pers` | 16 definitions or theorems | about 30% |
| `ConLecheX86/M4b/Proof/GenRec.lean` | `Bridge/Inductives/GenRec` | 94 definitions or theorems | about 40% |
| `ConLecheX86/M4b/Proof/Install.lean` | `Bridge/Inductives/Install` | 18 definitions or theorems | about 35% |
| `ConLecheX86/M4b/Proof/IotaRead.lean` | `Bridge/Inductives/IotaRead` | ten definitions or theorems | about 20% |
| `ConLecheX86/M4b/Proof/PosWalks.lean` | `Bridge/Inductives/PosWalks` | 44 definitions or theorems | about 70% |
| `ConLecheX86/M4b/Proof/Positivity.lean` | `Bridge/Inductives/Positivity` | 76 definitions or theorems | about 60% |
| `ConLecheX86/M4b/Proof/RecCheck.lean` | `Bridge/Inductives/RecCheck` | 60 definitions or theorems | about 60% |
| `ConLecheX86/M4b/Proof/Records.lean` | `Bridge/Inductives/Records` | 27 definitions or theorems | about 85% |
| `ConLecheX86/M4b/Proof/Rerun.lean` | `Bridge/Pers` | one definition or theorem | under 5% |
| `ConLecheX86/M4b/Proof/Sk/Need.lean` | `Bridge/Grind` | eight definitions or theorems | about 55% |
| `ConLecheX86/M4b/Proof/StreamRecs.lean` | `Bridge/Inductives/StreamRecs` | 24 definitions or theorems | about 40% |
| `ConLecheX86/M4b/Proof/StructInstall.lean` | `Bridge/Inductives/StructInstall` | one definition or theorem | about 10% |
| `ConLecheX86/M4b/Proof/StructParts.lean` | `Bridge/Core/Walks/Telescope` | 13 definitions or theorems | about 30% |
| `ConLecheX86/M4b/Proof/SumInstall.lean` | `Bridge/Inductives/SumInstall` | 16 definitions or theorems | about 30% |
| `ConLecheX86/M4b/RecCheck.lean` | `Arena/Inductives/RecCheck` | 11 definitions or theorems | about 75% |
| `ConLecheX86/M4b/Route.lean` | `Arena/CheckerBase` | two definitions or theorems | about 50% |
| `ConLecheX86/M4b/Shim.lean` | `Arena/Core` | 20 definitions or theorems | about 45% |
| `ConLecheX86/M4b/StreamRecs.lean` | `Arena/Inductives/StreamRecs` | 13 definitions or theorems | about 75% |
| `ConLecheX86/M4b/StructInstall.lean` | `Arena/Inductives/StructInstall` | three definitions or theorems | about 85% |
| `ConLecheX86/M4b/StructParts.lean` | `Arena/Inductives/StructParts` | five definitions or theorems | about 80% |
| `ConLecheX86/M4b/SumInstall.lean` | `Arena/Inductives/SumInstall` | four definitions or theorems | about 65% |
| `ConLecheX86/M6/PinsNoStr.lean` | `Arena/Denote` | two general lemmas, 9 lines | about 5% |
| `ConLecheX86/Prove/F11/Blk/InstallIBBumpCaps.lean` | `Bridge/Inductives/Install` | one definition or theorem | about 10% |
| `ConLecheX86/Prove/F11/Blk/InstallIBModel.lean` | `Bridge/Pers` | two definitions or theorems | about 10% |
| `ConLecheX86/Prove/F11/Blk/ReadBlockLps.lean` | `Bridge/Pers` | one general lemma, 11 lines | about 10% |
| `ConLecheX86/Prove/F11/Blk/ReadBlockModel.lean` | `Bridge/Pers` | one general lemma, 11 lines | about 5% |
| `ConLecheX86/Prove/F11/DgenModel.lean` | `Bridge/Pers` | two general lemmas, 15 lines | about 5% |
| `ConLecheX86/Prove/F11/DreadRead.lean` | `Arena/Inductives/ClassRead` | one definition, followed step by step | under 5% |
| `ConLecheX86/Prove/F11/DreadRecords.lean` | `Refine2/Inductives/ClassRead` | one definition | under 5% |
| `ConLecheX86/Prove/F11/Drv/CheckBlockModel.lean` | `Bridge/Pers` | one general lemma, 11 lines | under 5% |
| `ConLecheX86/Prove/F11/Drv/CheckBlockPassModel.lean` | `Bridge/Pers` | one general lemma, 11 lines | about 60% |
| `ConLecheX86/Prove/F11/Drv/CheckBlockSpec.lean` | `Arena/Inductives/BlockTail` | one definition or theorem | about 5% |
| `ConLecheX86/Prove/F11/Drv/CheckBlockTailR2L.lean` | `Bridge/Pers` | one general lemma, 11 lines | about 15% |
| `ConLecheX86/Prove/F11/Drv/PassFreezeModel.lean` | `Bridge/Pers` | two general lemmas, 15 lines | about 15% |
| `ConLecheX86/Prove/F11/EnvKeepRead.lean` | `Bridge/Pers` | one general lemma, 11 lines | under 5% |
| `ConLecheX86/Prove/F11/G0/LooseLink.lean` | `Bridge/Core/Walks/Telescope` | eight definitions or theorems | about 15% |
| `ConLecheX86/Prove/F11/G0/StripModel.lean` | `Arena/ExprOps` | one step of a definition | under 5% |
| `ConLecheX86/Prove/F11/G2/Tele.lean` | `Bridge/Pers` | one general lemma, 11 lines | about 10% |
| `ConLecheX86/Prove/F11/G4/P1TmajAt.lean` | `Arena/Inductives/RecCheck` | one record | about 5% |
| `ConLecheX86/Prove/F11/G4/P2Spec.lean` | `Arena/Inductives/GenRec` | one definition or theorem | about 5% |
| `ConLecheX86/Prove/F11/Iota/Model.lean` | `Arena/Inductives/IotaRead` | passages of proofs or definitions | about 15% |
| `ConLecheX86/Prove/F11/Leaf/CtorResidModel.lean` | `Bridge/Pers` | two general lemmas, 15 lines | about 10% |
| `ConLecheX86/Prove/F11/Leaf/FamTeleModel.lean` | `Bridge/Pers` | one general lemma, 11 lines | about 15% |
| `ConLecheX86/Prove/F11/LeafForm.lean` | `Arena/Inductives/StructInstall` | one definition, followed step by step | under 5% |
| `ConLecheX86/Prove/F11/NestN/NctxForms.lean` | `Arena/Inductives/BlockInstall` | one definition, without its first line | about 5% |
| `ConLecheX86/Prove/F11/Tbl/RecFireModel.lean` | `Bridge/Pers` | one general lemma, 11 lines | about 5% |

The other 26 follow con-ron in part, by their own word; no whole passage of it was found in them:
`ConLecheX86/F2/Model/Layout.lean`, `ConLecheX86/M1/Layout.lean`, `ConLecheX86/M1/Store.lean`,
`ConLecheX86/M3a/IotaLinkBase.lean`, `ConLecheX86/M3a/IotaPartsLink.lean`, `ConLecheX86/M3a/IotaRecLink.lean`,
`ConLecheX86/M3a/IotaSpec.lean`, `ConLecheX86/M3a/RedLink.lean`, `ConLecheX86/M3a/WalkBase.lean`,
`ConLecheX86/M3b/Binders.lean`, `ConLecheX86/M3b/BindersLemmas.lean`, `ConLecheX86/M3b/InferLink.lean`,
`ConLecheX86/M3b/Leaves.lean`, `ConLecheX86/M3b/Proj.lean`, `ConLecheX86/M3b/Runs.lean`, `ConLecheX86/M3b/Spine.lean`,
`ConLecheX86/M3c/Whnf.lean`, `ConLecheX86/M3k/Knot.lean`, `ConLecheX86/M3k/Model.lean`, `ConLecheX86/M4a/Kind.lean`,
`ConLecheX86/M4b/Arm.lean`, `ConLecheX86/M4b/IndLink.lean`, `ConLecheX86/M4b/Link.lean`,
`ConLecheX86/M4b/Proof/Facts.lean`, `ConLecheX86/M4b/RefCore.lean`, `ConLecheX86/Prove/Pins/IdnameLemmas.lean`.

The repositories of con-leche, con-ron and con-agua have no NOTICE file, and their Lean files carry no copyright line;
nothing of that kind was taken out here.

The export that `check.sh` makes holds declarations of Lean's library, of con-leche, of Kraken and of this
repository's own proofs as kernel terms. It is made on your machine and is not part of the repository; whoever passes
it on passes these licences on with it.
