import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Model2.Copy3
import ConLecheX86.Prove.F11.BelowKeep.DK

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.BelowKeep.DKA

namespace ConLecheX86.F2.Compose.BelowTop

structure Leaves (T : ConLecheX86.F2.Prove.F11.TierI) : Prop where
  /-- image `IndRoute.dkx_checkBlockDelta_ofF2` at `T` -/
  checkBlockDelta_ofF2 :
    (∀ (mode : ConLeche.CheckMode) (fe : EnvV) (nP : Nat) (ms : List MemberShape),
      DKX (@reduceMembersF2 RState T.I mode fe nP ms)) →
    (∀ (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (isRec : Bool),
      DKX (@checkBlockPassOnceF2 RState T.I mode fe p isRec)) →
    (∀ (p : BlockShape) (ms : List MemberShape), DKX (@blockTablesF2 RState T.I p ms)) →
    (∀ (mode : ConLeche.CheckMode) (block : List CInfoH) (q : BlockPass) (Q : List ProjTableH),
      DKX (@checkBlockTailF2 RState T.I mode block q Q)) →
    ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p₀ : BlockShape),
      DKX (@checkBlockDeltaF2 RState T.I mode fe block p₀)
  /-- image `Drv.DeclKeepRM.dkx_reduceMembersF2` at `T` and its law -/
  reduceMembersF2 : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (nP : Nat) (ms : List MemberShape),
    DKX (@reduceMembersF2 RState T.I mode fe nP ms)
  /-- image `Drv.BlockTablesKeep.dkx_blockTablesF2` at `T` -/
  blockTablesF2 : ∀ (p : BlockShape) (ms : List MemberShape), DKX (@blockTablesF2 RState T.I p ms)
  /-- image `IndRoute.dkx_checkBlockIndsF2` at `T` and its law -/
  checkBlockIndsF2 : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (isRec : Bool),
    DKX (@checkBlockIndsF2 RState T.I mode fe p isRec)
  /-- image `Shared.dkx_checkBlockCtorsF2` at `T` and its law -/
  checkBlockCtorsF2 : ∀ (mode : ConLeche.CheckMode) (fe₀ fe : EnvV) (p : BlockShape) (ms : List MemberShape),
    DKX (@checkBlockCtorsF2 RState T.I mode fe₀ fe p ms)
  blockNestCtxMkF2 : ∀ (p : BlockShape), DKX (@blockNestCtxMkF2 RState T.I p)
  /-- image `ClassWalk.dkx_checkBlockClassesF2` at `T` and its law -/
  checkBlockClassesF2 : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (params : List Handle),
    DKX (@checkBlockClassesF2 RState T.I mode fe p params)
  /-- image `Replace.dkx_classSeedsF2` at `T` -/
  classSeedsF2 : ∀ (ctx : NestCtx) (holes : List Handle) (ms : List TargetMajor),
    DKX (@classSeedsF2 RState T.I ctx holes ms)
  /-- image `NestWalk.dkx_nestSeedsF2` at `T` and its law -/
  nestSeedsF2 : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx) (seeds : List (NestKey × Nat))
      (ns : NestState), DKX (@nestSeedsF2 RState T.I mode fe ctx seeds ns)
  /-- image `PosWalk.dkx_nestUniformF2` at `T` and the closed crest walk (record: `NestWalk.dkx_nestCanonCrest`) -/
  nestUniformF2 : ∀ (ctx : NestCtx) (cs : List (List (CValH × Nat))), DKX (@nestUniformF2 RState T.I ctx cs)
  /-- image `PosWalk.dkx_nestRootF2` at `T` and the closed constructor walk (record: `NestWalk.dkx_nestCtors`) -/
  nestRootF2 : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx) (holes : List Handle)
      (cs : List (List (CValH × Nat))) (ns : NestState) (outs : List (List (List NestFieldKind × Handle))),
    DKX (@nestRootF2 RState T.I mode fe ctx holes cs ns outs)
  /-- the zero level -/
  zeroLevelF2 : DKX (@zeroLevelF2 RState T.I)
  /-- the level comparison -/
  lvlEq : ∀ (a b : Handle), DKX (@lvlEq? RState T.I a b)
  /-- image `PosWalk.dkx_checkAbsCtorSortsAllF2` at `T` -/
  checkAbsCtorSortsAllF2 : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx) (isProp : Bool)
      (cs : List (List (CValH × Nat))) (outs : List (List (List NestFieldKind × Handle))),
    DKX (@checkAbsCtorSortsAllF2 RState T.I mode fe ctx isProp cs outs)
  /-- image `Drv.DeclKeep.dkx_blockIsRecF2` at `T` -/
  blockIsRec : ∀ (p : BlockShape), DKX (@blockIsRec RState T.I p)
  /-- image `Drv.DeclKeep.dkx_blockFlagsCheckF2` at `T` -/
  blockFlagsCheck : ∀ (p : BlockShape) (isRec : Bool) (Ms : List TargetMajor) (fe : EnvV),
    DKX (@blockFlagsCheck RState T.I p isRec Ms fe)
  /-- image `IndRoute.dkx_bumpLGenNF2` at `T` -/
  bumpLGenN : ∀ (n : Nat), DKX (@bumpLGenN RState T.I n)
  /-- image `Shared.dkx_openPisAtFvarsFF2` at `T` -/
  openPisAtFvarsFF2 : ∀ (n : Nat) (e : Handle) (i : Nat), DKX (@openPisAtFvarsFF2 RState T.I n e i)
  /-- image `Shared.dkx_checkStructFieldSortsIF2` at `T` and its law -/
  checkStructFieldSortsIF2 : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (isProp large : Bool) (sh : Handle)
      (nP : Nat) (fvs idxArgs : List Handle) (j : Nat),
    DKX (@checkStructFieldSortsIF2 RState T.I mode fe isProp large sh nP fvs idxArgs j)
  /-- image `Drv.StructProjTableDeclKeep.dkx_checkStructProjTableF2` at `T` -/
  checkStructProjTableF2 : ∀ (fe : EnvV) (t : ProjTableH), DKX (@checkStructProjTableF2 RState T.I t fe)
  /-- image `IndRoute.dkx_genRecCheckF2` at `T` and its law -/
  genRecCheckF2 :
    (∀ (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (formerTys : List Handle) (rd : ClassRead)
        (ms : List TargetMajor) (c : Nat) (rest : List TargetMajor),
      DKX (@classesCtorsF2 RState T.I mode fe p formerTys rd ms c rest)) →
    (∀ (g : ClassGen), DKX (@ClassGen.prefixBindersF2 RState T.I g)) →
    (∀ (mode : ConLeche.CheckMode) (fe : EnvV) (g : ClassGen) (k : Nat) (rcs : List RecShape) (cvs : List CValH)
        (cs : List Nat), DKX (@classRecTysOkF2 RState T.I mode fe g k rcs cvs cs)) →
    (∀ (mode : ConLeche.CheckMode) (feR : EnvV) (pushed : List Handle) (g : ClassGen) (recCls : List Nat)
        (cvGs cvs : List CValH) (cs : List Nat),
      DKX (@classRecsRulesOkF2 RState T.I mode feR pushed g recCls cvGs cvs cs)) →
    ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (nestedBit : Bool) (params : List Handle)
      (tbl : List NestCtorNf) (rd : ClassRead) (ms : List TargetMajor) (block : List CInfoH),
      DKX (@genRecCheckF2 RState T.I mode fe p nestedBit params tbl rd ms block)
  /-- image `Drv.DeclKeepCC.dkx_classesCtorsF2` at `T` and its law -/
  classesCtorsF2 : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (formerTys : List Handle)
      (rd : ClassRead) (ms : List TargetMajor) (c : Nat) (rest : List TargetMajor),
    DKX (@classesCtorsF2 RState T.I mode fe p formerTys rd ms c rest)
  /-- image `Drv.DeclKeepPBClose.dkx_prefixBinders_closedF2` at `T` -/
  prefixBinders_closedF2 : ∀ (g : ClassGen), DKX (@ClassGen.prefixBindersF2 RState T.I g)
  classRecTysOkF2 : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (g : ClassGen) (k : Nat) (rcs : List RecShape)
      (cvs : List CValH) (cs : List Nat), DKX (@classRecTysOkF2 RState T.I mode fe g k rcs cvs cs)
  /-- image `Drv.ClassRecsRulesDeclKeep.dkx_classRecsRulesOkF2` at `T` and its law -/
  classRecsRulesOkF2 :
    (∀ (ps : List Handle) (e : Handle), DKX (@allLevelParamsDefined RState T.I ps e)) →
    (∀ (fe : EnvV) (e : Handle), DKX (@constsResolveFFastF2 RState T.I fe e)) →
    (∀ (g : ClassGen) (recCls : List Nat) (cvGs : List CValH) (rlvls : Handle) (c : Nat) (x : ClassCtor),
      DKX (@classGenRuleF2 RState T.I g recCls cvGs rlvls c x)) →
    ∀ (mode : ConLeche.CheckMode) (feR : EnvV) (pushed : List Handle) (g : ClassGen) (recCls : List Nat)
      (cvGs cvs : List CValH) (cs : List Nat),
      DKX (@classRecsRulesOkF2 RState T.I mode feR pushed g recCls cvGs cvs cs)
  /-- image `Shared.dkx_allLevelParamsDefinedF2` at `T` -/
  allLevelParamsDefined : ∀ (lps : List Handle) (e : Handle), DKX (@allLevelParamsDefined RState T.I lps e)
  /-- image `Shared.dkx_constsResolveFFastF2` at `T` -/
  constsResolveFFastF2 : ∀ (fe : EnvV) (e : Handle), DKX (@constsResolveFFastF2 RState T.I fe e)
  /-- image `Drv.ClassGenRuleDeclKeep.dkx_classGenRuleF2` at `T` -/
  classGenRuleF2 : ∀ (g : ClassGen) (recCls : List Nat) (cvGs : List CValH) (rlvls : Handle) (c : Nat)
      (x : ClassCtor), DKX (@classGenRuleF2 RState T.I g recCls cvGs rlvls c x)
  /-- image `Drv.StreamRecKeep.dkx_streamRecCheckF2` at `T` and its law -/
  streamRecCheckF2 : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (rc : RecShape)
      (g : CValH × TargetMajor × List Handle), DKX (@streamRecCheckF2 RState T.I mode fe rc g)

end ConLecheX86.F2.Compose.BelowTop
