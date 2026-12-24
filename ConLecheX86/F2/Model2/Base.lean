module

public meta import Lean
public import ConLecheX86.F2.Store.Link2
public import ConLecheX86.F2.Store.InternC2Core
public import ConLecheX86.F2.Model2.RepairResOK
public import ConLecheX86.F2.Model2.RepairC2Back
public import ConLecheX86.F2.Models.AliasSites
public import ConLecheX86.F2.Models.AliasInd
public import ConLecheX86.F2.Models.AliasParse
public import ConLecheX86.F2.Models.AliasRec
public import ConLecheX86.F2.Models.AliasM3
public import ConLecheX86.F2.Models.AliasBlk
public import ConLecheX86.F2.Models.AliasCtor
public import ConLecheX86.F2.Models.AliasPins
public import ConLecheX86.F2.Models.AliasIlp
public import ConLecheX86.F2.Models.AliasIlpLink

public section

namespace ConLecheX86.F2Copy

open Lean

/-- The base map of definitions. -/
meta def Map.defs : Array (Name × Name) :=
  #[(`ConLecheX86.Model.Store.intern, `ConLecheX86.Model.Store.intern2),
    (`ConLecheX86.Model.Store.internE, `ConLecheX86.Model.Store.internE2),
    (`ConLecheX86.Model.Store.internL, `ConLecheX86.Model.Store.internL2),
    (`ConLecheX86.Model.Store.internLs, `ConLecheX86.Model.Store.internLs2),
    (`ConLecheX86.Model.Store.internN, `ConLecheX86.Model.Store.internN2),
    (`ConLecheX86.Model.Store.internS, `ConLecheX86.Model.Store.internS2),
    (`ConLecheX86.Model.Store.internB, `ConLecheX86.Model.Store.internB2),
    (`ConLecheX86.Model.Store.empty, `ConLecheX86.Model.Store.empty2),
    (`ConLecheX86.Model.Store.mkBVar, `ConLecheX86.Model.Store.mkBVar2),
    (`ConLecheX86.Model.Store.mkFVar, `ConLecheX86.Model.Store.mkFVar2),
    (`ConLecheX86.Model.Store.mkFVarN, `ConLecheX86.Model.Store.mkFVarN2),
    (`ConLecheX86.Model.Store.mkSort, `ConLecheX86.Model.Store.mkSort2),
    (`ConLecheX86.Model.Store.mkConst, `ConLecheX86.Model.Store.mkConst2),
    (`ConLecheX86.Model.Store.mkApp, `ConLecheX86.Model.Store.mkApp2),
    (`ConLecheX86.Model.Store.mkLam, `ConLecheX86.Model.Store.mkLam2),
    (`ConLecheX86.Model.Store.mkForallE, `ConLecheX86.Model.Store.mkForallE2),
    (`ConLecheX86.Model.Store.mkLetE, `ConLecheX86.Model.Store.mkLetE2),
    (`ConLecheX86.Model.Store.mkNatLit, `ConLecheX86.Model.Store.mkNatLit2),
    (`ConLecheX86.Model.Store.mkStrLit, `ConLecheX86.Model.Store.mkStrLit2),
    (`ConLecheX86.Model.Store.mkByteLit, `ConLecheX86.Model.Store.mkByteLit2),
    (`ConLecheX86.Model.Store.mkProj, `ConLecheX86.Model.Store.mkProj2),
    (`ConLecheX86.Model.Store.mkLZero, `ConLecheX86.Model.Store.mkLZero2),
    (`ConLecheX86.Model.Store.mkLSucc, `ConLecheX86.Model.Store.mkLSucc2),
    (`ConLecheX86.Model.Store.mkLMax, `ConLecheX86.Model.Store.mkLMax2),
    (`ConLecheX86.Model.Store.mkLIMax, `ConLecheX86.Model.Store.mkLIMax2),
    (`ConLecheX86.Model.Store.mkLParam, `ConLecheX86.Model.Store.mkLParam2),
    (`ConLecheX86.Model.Store.mkNAnon, `ConLecheX86.Model.Store.mkNAnon2),
    (`ConLecheX86.Model.Store.mkNStr, `ConLecheX86.Model.Store.mkNStr2),
    (`ConLecheX86.Model.Store.mkNNum, `ConLecheX86.Model.Store.mkNNum2),
    (`ConLecheX86.Link.addNode, `ConLecheX86.Link.addNode2),
    (`ConLecheX86.Model.Store.internMk, `ConLecheX86.Model.Store.internC2),
    (`ConLecheX86.Model.Store.internEMk, `ConLecheX86.Model.Store.internEC2),
    (`ConLecheX86.Model.Store.internLsMk, `ConLecheX86.Model.Store.internLsC2),
    (`ConLecheX86.Model.Store.internSMk, `ConLecheX86.Model.Store.internSC2),
    (`ConLecheX86.Model.Store.internBMk, `ConLecheX86.Model.Store.internBC2),
    (`ConLecheX86.Model.Store.mkNatLitMk, `ConLecheX86.Model.Store.mkNatLitC2)]

/-- The base map of theorems: pairs (target's statement the image) and loose pairs (statement differs). -/
meta def Map.thms : Array (Name × Name) :=
  #[(`ConLecheX86.Link.Kept.intern_fields, `ConLecheX86.Link.Kept.intern_fieldsF2),
    (`ConLecheX86.Link.Kept.ResOK.intern, `ConLecheX86.Link.Kept.ResOK.internF2),
    (`ConLecheX86.Link.Kept.intern_grows, `ConLecheX86.Link.Kept.intern_growsF2),
    (`ConLecheX86.Link.intern_spec, `ConLecheX86.Link.intern2_spec),
    (`ConLecheX86.Link.intern_cases, `ConLecheX86.Link.intern2_cases),
    (`ConLecheX86.Link.intern_none, `ConLecheX86.Link.intern2_none),
    (`ConLecheX86.Link.intern_res, `ConLecheX86.Link.intern2_res),
    (`ConLecheX86.Link.empty_WF, `ConLecheX86.Link.empty2_WF),
    (`ConLecheX86.Link.internLs_spec, `ConLecheX86.Link.internLs2_spec),
    (`ConLecheX86.Link.internS_spec, `ConLecheX86.Link.internS2_spec),
    (`ConLecheX86.Link.internB_spec, `ConLecheX86.Link.internB2_spec),
    (`ConLecheX86.Link.addNode_ext, `ConLecheX86.Link.addNode2_ext),
    (`ConLecheX86.Link.addNode_nodes, `ConLecheX86.Link.addNode2_nodes),
    (`ConLecheX86.Link.addNode_node?, `ConLecheX86.Link.addNode2_node?),
    (`ConLecheX86.Link.addNode_index, `ConLecheX86.Link.addNode2_index),
    (`ConLecheX86.Link.addNode_hdrD, `ConLecheX86.Link.addNode2_hdrD),
    (`ConLecheX86.Link.addNode_WF, `ConLecheX86.Link.addNode2_WF),
    (`ConLecheX86.Link.addNode_node_top, `ConLecheX86.Link.addNode2_node_place),
    (`ConLecheX86.Link.mkBVar_spec, `ConLecheX86.Link.mkBVar2_spec),
    (`ConLecheX86.Link.mkFVar_spec, `ConLecheX86.Link.mkFVar2_spec),
    (`ConLecheX86.Link.mkFVar_eq, `ConLecheX86.Link.mkFVar2_eq),
    (`ConLecheX86.Link.mkFVar_ok, `ConLecheX86.Link.mkFVar2_ok),
    (`ConLecheX86.Link.internFVar_spec, `ConLecheX86.Link.internFVar2_spec),
    (`ConLecheX86.Link.mkSort_spec, `ConLecheX86.Link.mkSort2_spec),
    (`ConLecheX86.Link.mkConst_spec, `ConLecheX86.Link.mkConst2_spec),
    (`ConLecheX86.Link.mkApp_spec, `ConLecheX86.Link.mkApp2_spec),
    (`ConLecheX86.Link.mkLam_spec, `ConLecheX86.Link.mkLam2_spec),
    (`ConLecheX86.Link.mkForallE_spec, `ConLecheX86.Link.mkForallE2_spec),
    (`ConLecheX86.Link.mkLetE_spec, `ConLecheX86.Link.mkLetE2_spec),
    (`ConLecheX86.Link.mkNatLit_spec, `ConLecheX86.Link.mkNatLit2_spec),
    (`ConLecheX86.Link.mkStrLit_spec, `ConLecheX86.Link.mkStrLit2_spec),
    (`ConLecheX86.Link.mkByteLit_spec, `ConLecheX86.Link.mkByteLit2_spec),
    (`ConLecheX86.Link.mkProj_spec, `ConLecheX86.Link.mkProj2_spec),
    (`ConLecheX86.Link.mkLZero_spec, `ConLecheX86.Link.mkLZero2_spec),
    (`ConLecheX86.Link.mkLSucc_spec, `ConLecheX86.Link.mkLSucc2_spec),
    (`ConLecheX86.Link.mkLMax_spec, `ConLecheX86.Link.mkLMax2_spec),
    (`ConLecheX86.Link.mkLIMax_spec, `ConLecheX86.Link.mkLIMax2_spec),
    (`ConLecheX86.Link.mkLParam_spec, `ConLecheX86.Link.mkLParam2_spec),
    (`ConLecheX86.Link.mkNAnon_spec, `ConLecheX86.Link.mkNAnon2_spec),
    (`ConLecheX86.Link.mkNStr_spec, `ConLecheX86.Link.mkNStr2_spec),
    (`ConLecheX86.Link.mkNNum_spec, `ConLecheX86.Link.mkNNum2_spec),
    (`ConLecheX86.Link.internMk_spec, `ConLecheX86.Link.internC2_spec),
    (`ConLecheX86.Link.internLsMk_spec, `ConLecheX86.Link.internLsC2_spec),
    (`ConLecheX86.Link.internSMk_spec, `ConLecheX86.Link.internSC2_spec),
    (`ConLecheX86.Link.internBMk_spec, `ConLecheX86.Link.internBC2_spec),
    (`ConLecheX86.Link.mkNatLitMk_spec, `ConLecheX86.Link.mkNatLitC2_spec),
    (`ConLecheX86.Link.Kept.internMk_fields, `ConLecheX86.Link.Kept.intern_fieldsC2),
    (`ConLecheX86.Link.Kept.ResOK.internMk, `ConLecheX86.Link.Kept.ResOK.internC2),
    (`ConLecheX86.Link.Kept.internMk_grows, `ConLecheX86.Link.Kept.intern_growsC2),
    (`ConLecheX86.Link.IP.internMk_runs, `ConLecheX86.Link.IP.intern_runsC2),
    (`ConLecheX86.Link.Parse.Grow.internMk_step, `ConLecheX86.Link.Parse.Grow.intern_stepC2)]

/-- The memo pass's definitions of the second form of the state. -/
meta def Map.memoDefs : Array (Name × Name) :=
  #[(`ConLecheX86.Model.RState.flushT, `ConLecheX86.Model.RState.flushT2),
    (`ConLecheX86.Model.RState.init, `ConLecheX86.Model.RState.init2),
    (`ConLecheX86.Model.xLogOf, `ConLecheX86.Model.xLogOfF2),
    (`ConLecheX86.Model.pairLogOf, `ConLecheX86.Model.pairLogOfF2),
    (`ConLecheX86.Model.localLogOf, `ConLecheX86.Model.localLogOfF2)]

/-- The memo pass's theorem pairs. -/
meta def Map.memoThms : Array (Name × Name) :=
  #[(`ConLecheX86.Link.Kept.SubT.flushT, `ConLecheX86.Link.Kept.SubT.flushT2),
    (`ConLecheX86.Link.Kept.KOK.flushT, `ConLecheX86.Link.Kept.KOK.flushT2)]

meta def Map.hitInd : Array (Name × Name) :=
  #[]

meta def Map.hitRerun : Array (Name × Name) :=
  #[]

meta def Map.hitRest : Array (Name × Name) :=
  #[]

meta def Map.blockDefs : Array (Name × Name) :=
  #[(`ConLecheX86.Model.Ind.checkBlockPass, `ConLecheX86.Model.Ind.checkBlockPassOnceF2),
    (`ConLecheX86.Model.substLsNodeW, `ConLecheX86.Model.substLsNodeWMkF2),
    (`ConLecheX86.Model.Parse.nameEntry, `ConLecheX86.Model.Parse.nameEntryMkF2),
    (`ConLecheX86.Model.Red.natLitToCtor, `ConLecheX86.Model.Red.natLitToCtorMkF2),
    (`ConLecheX86.Model.Parse.exprNode, `ConLecheX86.Model.Parse.exprNodeMkF2),
    (`ConLecheX86.Model.Ind.blockRecNameSetOk, `ConLecheX86.Model.Ind.blockRecNameSetOkMkF2),
    (`ConLecheX86.Model.Ind.annWitness, `ConLecheX86.Model.Ind.annWitnessMkF2),
    (`ConLecheX86.Model.Ind.targetMajorDefault, `ConLecheX86.Model.Ind.targetMajorDefaultMkF2),
    (`ConLecheX86.Model.Ind.targetRecPins, `ConLecheX86.Model.Ind.targetRecPinsMkF2),
    (`ConLecheX86.Model.M3c.reduceNatH, `ConLecheX86.Model.M3c.reduceNatHMkF2),
    (`ConLecheX86.Model.M3c.natPredH?, `ConLecheX86.Model.M3c.natPredH?MkF2),
    (`ConLecheX86.Model.Ind.readBlockShape, `ConLecheX86.Model.Ind.readBlockShapeMkF2),
    (`ConLecheX86.Model.Ind.BlockShape.nestCtx, `ConLecheX86.Model.Ind.BlockShape.nestCtxMkF2),
    (`ConLecheX86.Model.Ind.blockNestCtx, `ConLecheX86.Model.Ind.blockNestCtxMkF2),
    (`ConLecheX86.Model.Ind.classRulesOk, `ConLecheX86.Model.Ind.classRulesOkMkF2),
    (`ConLecheX86.Model.Ind.ctorLevelsAt, `ConLecheX86.Model.Ind.ctorLevelsAtMkF2),
    (`ConLecheX86.Model.Ind.structCtorResidOk, `ConLecheX86.Model.Ind.structCtorResidOkMkF2),
    (`ConLecheX86.Model.Ind.checkSumCtor, `ConLecheX86.Model.Ind.checkSumCtorMkF2),
    (`ConLecheX86.Model.Pins.entH, `ConLecheX86.Model.Pins.entHMkF2),
    (`ConLecheX86.Model.Pins.opH, `ConLecheX86.Model.Pins.opHMkF2),
    (`ConLecheX86.Model.Pins.setH, `ConLecheX86.Model.Pins.setHMkF2),
    (`ConLecheX86.Model.Builtin.stepH, `ConLecheX86.Model.Builtin.stepHMkF2),
    (`ConLecheX86.Model.instLPW, `ConLecheX86.Model.instLPWTF2)]

meta def Map.blockThms : Array (Name × Name) :=
  #[(`ConLecheX86.Link.Ind.checkBlockPass_of, `ConLecheX86.Link.Ind.checkBlockPassOnce_ofF2),
    ((.str (.str (.str (.str (.num `_private.ConLecheX86.M4b.Proof.BlockTail 0) "ConLecheX86") "Link") "Ind") "checkBlockPass_base_bt'"),
      `ConLecheX86.Link.Ind.checkBlockPassOnce_baseF2),
    (`ConLecheX86.Link.substLsNodeW_spec, `ConLecheX86.Link.substLsNodeWMk_specF2),
    (`ConLecheX86.Link.substLsNodeW_spec_ext, `ConLecheX86.Link.substLsNodeWMk_spec_extF2),
    (`ConLecheX86.Link.IP.natLitToCtor_runs, `ConLecheX86.Link.IP.natLitToCtorMk_runsF2),
    (`ConLecheX86.Link.Parse.nameLink, `ConLecheX86.Link.Parse.nameLinkMkF2),
    (`ConLecheX86.Link.Parse.Grow.nameEntry_grows, `ConLecheX86.Link.Parse.Grow.nameEntryMk_growsF2),
    (`ConLecheX86.Link.Parse.Entries.exprNode_spec, `ConLecheX86.Link.Parse.Entries.exprNodeMk_specF2),
    (`ConLecheX86.Link.Parse.Grow.exprNode_grows, `ConLecheX86.Link.Parse.Grow.exprNodeMk_growsF2),
    (`ConLecheX86.Link.Ind.blockRecNameSetOk_spec, `ConLecheX86.Link.Ind.blockRecNameSetOkMk_specF2),
    ((.str (.str (.str (.str (.num `_private.ConLecheX86.M4b.Proof.IotaRead 0) "ConLecheX86") "Link") "Ind") "annWitness_run_ir'"),
      `ConLecheX86.Link.Ind.annWitnessMk_run_ir'F2),
    (`ConLecheX86.Link.Ind.annWitness_run, `ConLecheX86.Link.Ind.annWitnessMk_runF2),
    (`ConLecheX86.Link.Ind.targetMajorDefault_spec, `ConLecheX86.Link.Ind.targetMajorDefaultMk_specF2),
    (`ConLecheX86.Link.Ind.targetRecPins_spec, `ConLecheX86.Link.Ind.targetRecPinsMk_specF2),
    (`ConLecheX86.Link.M3c.reduceNatH_spec, `ConLecheX86.Link.M3c.reduceNatHMk_specF2),
    (`ConLecheX86.Link.M3c.natPredH?_spec, `ConLecheX86.Link.M3c.natPredH?Mk_specF2),
    (`ConLecheX86.Link.Ind.readBlockShape_run, `ConLecheX86.Link.Ind.readBlockShapeMk_runF2),
    (`ConLecheX86.Link.Ind.BlockShape.nestCtx_spec, `ConLecheX86.Link.Ind.BlockShape.nestCtxMk_specF2),
    (`ConLecheX86.Link.Ind.blockNestCtx_spec, `ConLecheX86.Link.Ind.blockNestCtxMk_specF2),
    (`ConLecheX86.Link.Rerun.nestCtx_SO, `ConLecheX86.Link.Rerun.nestCtxMk_SOF2),
    (`ConLecheX86.Link.Rerun.blockNestCtx_SO, `ConLecheX86.Link.Rerun.blockNestCtxMk_SOF2),
    (`ConLecheX86.Link.Ind.structCtorResidOk_spec, `ConLecheX86.Link.Ind.structCtorResidOkMk_specF2),
    (`ConLecheX86.Link.Ind.checkSumCtor_spec_b, `ConLecheX86.Link.Ind.checkSumCtorMk_spec_bF2),
    (`ConLecheX86.Link.Ind.ctorLevelsAt_run, `ConLecheX86.Link.Ind.ctorLevelsAtMk_runF2),
    ((.str (.str (.str (.str (.num `_private.ConLecheX86.M4b.Proof.IotaRead 0) "ConLecheX86") "Link") "Ind") "ctorLevelsAt_run_ir'"),
      `ConLecheX86.Link.Ind.ctorLevelsAtMk_run_ir'F2),
    (`ConLecheX86.Link.Ind.classRulesOk_spec, `ConLecheX86.Link.Ind.classRulesOkMk_specF2),
    (`ConLecheX86.Link.entH_spec, `ConLecheX86.Link.entHMk_specF2),
    (`ConLecheX86.Link.opH_specI, `ConLecheX86.Link.opHMk_specIF2),
    (`ConLecheX86.Link.PinsG.opH_growsI, `ConLecheX86.Link.PinsG.opHMk_growsIF2),
    (`ConLecheX86.Link.setH_spec, `ConLecheX86.Link.setHMk_specF2),
    (`ConLecheX86.Link.PinsG.entH_grows, `ConLecheX86.Link.PinsG.entHMk_growsF2),
    (`ConLecheX86.Link.setH_grows, `ConLecheX86.Link.setHMk_growsF2),
    (`ConLecheX86.Link.stepH_spec, `ConLecheX86.Link.stepHMk_specF2),
    (`ConLecheX86.Link.NatPins.setH_wfGrows, `ConLecheX86.Link.NatPins.setHMk_wfGrowsF2),
    (`ConLecheX86.Link.instLPW_spec', `ConLecheX86.Link.instLPWT_spec'F2),
    (`ConLecheX86.Link.instLPW_spec, `ConLecheX86.Link.instLPWT_specF2),
    (`ConLecheX86.Link.instLPW_spec_mapM, `ConLecheX86.Link.instLPWT_spec_mapMF2),
    (`ConLecheX86.Link.instLPW_spec_node, `ConLecheX86.Link.instLPWT_spec_nodeF2),
    (`ConLecheX86.Link.instLPW_spec'_ext, `ConLecheX86.Link.instLPWT_spec'_extF2),
    (`ConLecheX86.Link.instLPW_spec_ext, `ConLecheX86.Link.instLPWT_spec_extF2),
    (`ConLecheX86.Link.instLPW_spec_mapM_ext, `ConLecheX86.Link.instLPWT_spec_mapM_extF2),
    (`ConLecheX86.Link.instLPW_spec_node_ext, `ConLecheX86.Link.instLPWT_spec_node_extF2)]

meta def Select.blockDefer : Array Name :=
  #[`ConLecheX86.Model.Ind.checkBlockPositivity]

meta def Select.f2Mods (env : Environment) (paths : Array Name) : Array Name :=
  paths.foldl (fun acc p =>
    let w := `DraftSide.F2 ++ p
    let c := `ConLecheX86.F2 ++ p
    let hits := #[w, c].filter fun m => (env.getModuleIdx? m).isSome
    acc ++ (if hits.isEmpty then #[w] else hits)) #[]

meta def Select.f2Moved (env : Environment) (mods : Array Name) : Array Name :=
  mods.foldl (fun acc m =>
    let c := m.replacePrefix `DraftSide.F2 `ConLecheX86.F2
    if c == m then acc.push m else
      let hits := #[m, c].filter fun x => (env.getModuleIdx? x).isSome
      acc ++ (if hits.isEmpty then #[m] else hits)) #[]

meta def Select.f2Side : Array Name := #[`DraftSide, `ConLecheX86.F2]

meta def Select.blockMods (env : Environment) : Array Name := Select.f2Mods env
  #[`Models.BlockOnce, `Models.AliasMk, `Models.AliasSites, `Models.AliasInd,
    `Models.AliasParse,
    `Models.AliasRec,
    `Models.AliasM3,
    `Models.AliasBlk,
    `Models.AliasCtor,
    `Models.AliasPins,
    `Models.AliasIlp, `Models.AliasIlpLink]

/-- The PARAMETER map: a copy that reaches `putURaw2` takes the limits `L : Lim2` first; the default
the closed proofs use is `ConLecheX86.F2Copy.Param.memo`. -/
meta def MapP.memo : Array (Name × Name) :=
  #[(`ConLecheX86.Model.RState.putURaw, `ConLecheX86.Model.RState.putURaw2)]

meta def Select.forbid : Array Name :=
  #[`ConLecheX86.Model.Store.Tiles, `ConLecheX86.Model.Store.Packed, `ConLecheX86.Model.Store.TiledTo,
    `ConLecheX86.Model.Node.words]

/-- SELECTION only: the modules of `ConLecheX86.M3a.SpineLink`'s closure in M2..M6. -/
meta def Select.spine : Array Name :=
  #[`ConLecheX86.M3a.WalkBase, `ConLecheX86.M3a.InstRev, `ConLecheX86.M3a.Inst1, `ConLecheX86.M3a.Spine,
    `ConLecheX86.M3a.WalkLinkBase, `ConLecheX86.M4a.WkBase, `ConLecheX86.M4a.Env, `ConLecheX86.M3k.Iface,
    `ConLecheX86.M2.EnvGrow, `ConLecheX86.M2.Defs, `ConLecheX86.M2.Facts, `ConLecheX86.M2.Ext, `ConLecheX86.M2.ResOK,
    `ConLecheX86.M3a.WalkGrowLink, `ConLecheX86.M3a.Inst1Link, `ConLecheX86.M3a.SpineLink]

/-- SELECTION only: U5's modules. -/
meta def Select.u5 (env : Environment) : Array Name := Select.f2Mods env
  #[`Models.Strict, `Models.StrictLink, `Models.StrictLinkStated, `Models.StrictBodies, `Models.LetNest, `Models.LamWanted, `Models.LamWantedPure, `Models.LamWantedLink, `Models.LamWantedKept, `Models.LetNestLink, `Models.LamWantedSpine, `Models.PropIrrel, `Models.PropIrrelLink, `Models.Fused, `Models.FusedLink, `Models.FusedLinkStated, `Models.DefeqG, `Models.DefeqGLink, `Models.Bodies, `Models.BodiesPI]

/-- The roots of the map: every source of a definition row and of the parameter map. -/
meta def Select.roots : Array Name :=
  (Map.defs ++ Map.memoDefs ++ Map.blockDefs ++ MapP.memo).map (·.1)

/-- What the first store pass (`Copy1`) defers: the memo roots, the block pass (its row's target is made by this
pass) and `Select.blockDefer`. -/
meta def Select.copy1Defer : Array Name :=
  (MapP.memo ++ Map.memoDefs ++ Map.blockDefs).map (·.1) ++ Select.blockDefer

/-- What the later store passes (`Copy2`, `Copy3`) defer: the memo roots and `Select.blockDefer`. -/
meta def Select.storeDefer : Array Name :=
  (MapP.memo ++ Map.memoDefs).map (·.1) ++ Select.blockDefer

meta def Allow.edges : Array (Name × Name) :=
  #[(`ConLecheX86.Model.RState.putURaw2, `ConLecheX86.Model.RState.putURaw),
    (`ConLecheX86.F2.Prove.F7.cacheWords2, `ConLecheX86.Prove.F7.cacheWords)]

end ConLecheX86.F2Copy
