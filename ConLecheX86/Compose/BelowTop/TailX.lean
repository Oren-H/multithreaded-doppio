import ConLecheX86.Compose.BelowTop.PassX
import ConLecheX86.Prove.F11.BelowKeep.Drv.ClassesCtorsDeclKeep
import ConLecheX86.Prove.F11.BelowKeep.Drv.ClassRecTysDeclKeepClose
import ConLecheX86.Prove.F11.BelowKeep.Drv.ClassRecsRulesDeclKeep
import ConLecheX86.Prove.F11.BelowKeep.Drv.ClassGenRuleDeclKeep
import ConLecheX86.Prove.F11.BelowKeep.Drv.StructProjTableDeclKeep
import ConLecheX86.Prove.F11.BelowKeep.Drv.BlockFlagsDeclKeep
import ConLecheX86.Prove.F11.BelowKeep.Drv.PrefixBindersDeclKeepClose
import ConLecheX86.M4b.StreamRecs

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.DKA
open ConLecheX86.Prove.F11.BelowKeep.TierLaw (KeepsExtTop)

namespace ConLecheX86.Compose.BelowTop.TailX

variable (T : TierI)

/-- **The generated recursors**, given the prefix binders. -/
theorem dkx_genRecCheck_pre (hT : KeepsExtTop T) (h_pre : ∀ g : ClassGen, DKX (@ClassGen.prefixBinders RState T.I g))
    (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (nestedBit : Bool)
    (params : List Handle) (tbl : List NestCtorNf) (rd : ClassRead) (ms : List TargetMajor)
    (block : List CInfoH) :
    DKX (@genRecCheck RState T.I mode fe p nestedBit params tbl rd ms block) :=
  IndRoute.dkx_genRecCheck T hT (Drv.DeclKeepCC.dkx_classesCtors T hT) h_pre
    (fun mode fe g k rcs cvs cs => Drv.DeclKeepCRTClose.dkx_classRecTysOk' T hT mode fe g k rcs cvs cs)
    (fun mode feR pushed g recCls cvGs cvs cs =>
      Drv.ClassRecsRulesDeclKeep.dkx_classRecsRulesOk T hT (Shared.dkx_allLevelParamsDefined T)
        (Shared.dkx_constsResolveFFast T) (Drv.ClassGenRuleDeclKeep.dkx_classGenRule T)
        mode feR pushed g recCls cvGs cvs cs)
    mode fe p nestedBit params tbl rd ms block

theorem dkx_streamKCheck (p : BlockShape) :
    ∀ (rcs : List RecShape) (gs : List (CValH × TargetMajor × List Handle)),
      DKX (streamKCheck (σ := RState) p rcs gs) := by
  intro rcs
  induction rcs with
  | nil => intro gs; rw [streamKCheck.eq_def]; cases gs <;> exact DKX.pure _
  | cons rc rcs ih =>
    intro gs
    rw [streamKCheck.eq_def]
    cases gs with
    | nil => exact DKX.pure _
    | cons g gs => dkY

theorem dkx_checkBlockTables (fe : EnvV) :
    ∀ (Q : List ProjTableH), DKX (@checkBlockTables RState T.I fe Q) := by
  have h := Drv.StructProjTableDeclKeep.dkx_checkStructProjTable T fe
  letI : IndCtx RState := T.I
  intro Q
  induction Q with
  | nil => rw [checkBlockTables.eq_def]; dkY
  | cons t rest ih => rw [checkBlockTables.eq_def]; dkY

theorem dkx_checkBlockIdxSorts (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) :
    ∀ (ms : List MemberShape), DKX (@checkBlockIdxSorts RState T.I mode fe p ms) := by
  have hop := Shared.dkx_openPisAtFvarsF T
  have hfs := Shared.dkx_checkStructFieldSortsI T hT mode fe
  have hu : ∀ {α : Type} (o : Option α) (e : CheckError), DKX (unwrapOr (σ := RState) o e) :=
    fun o e => Shared.dkx_unwrapOr o e
  letI : IndCtx RState := T.I
  intro ms
  induction ms with
  | nil => rw [checkBlockIdxSorts.eq_def]; dkY
  | cons m rest ih => rw [checkBlockIdxSorts.eq_def]; dkY

theorem dkx_streamRecsCheck (mode : ConLeche.CheckMode) (fe : EnvV)
    (h : ∀ rc g, DKX (@streamRecCheck RState T.I mode fe rc g)) :
    ∀ (rcs : List RecShape) (gs : List (CValH × TargetMajor × List Handle)),
      DKX (@streamRecsCheck RState T.I mode fe rcs gs) := by
  letI : IndCtx RState := T.I
  intro rcs
  induction rcs with
  | nil => intro gs; rw [streamRecsCheck.eq_def]; cases gs <;> dkY
  | cons rc rcs ih =>
    intro gs
    rw [streamRecsCheck.eq_def]
    cases gs with
    | nil => dkY
    | cons g gs => dkY

theorem dkx_checkBlockBound (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) :
    DKX (@checkBlockBound RState T.I mode fe p) := by
  have h := Shared.dkx_checkBlockCtors T hT mode
  letI : IndCtx RState := T.I
  rw [checkBlockBound.eq_def]
  dkY

theorem dkx_checkBlockFlags (q : BlockPass) : DKX (@checkBlockFlags RState T.I q) := by
  have hir := Drv.DeclKeep.dkx_blockIsRec T
  have hfc := Drv.DeclKeep.dkx_blockFlagsCheck T
  letI : IndCtx RState := T.I
  rw [checkBlockFlags.eq_def]
  dkY

theorem dkx_checkBlockTail (hT : KeepsExtTop T)
    (h_pre : ∀ g : ClassGen, DKX (@ClassGen.prefixBinders RState T.I g))
    (h_sr : ∀ mode fe rc g, DKX (@streamRecCheck RState T.I mode fe rc g))
    (mode : ConLeche.CheckMode) (block : List CInfoH) :
    ∀ (q : BlockPass) (Q : List ProjTableH), DKX (@checkBlockTail RState T.I mode block q Q) := by
  have h1 := dkx_checkBlockFlags T
  have h2 := dkx_checkBlockBound T hT mode
  have h3 := dkx_checkBlockIdxSorts T hT mode
  have h4 : ∀ fe p nested params tbl rd ms,
      DKX (@checkBlockRec RState T.I mode fe p nested params tbl rd ms block) := by
    intro fe p nested params tbl rd ms
    letI : IndCtx RState := T.I
    rw [checkBlockRec.eq_def]
    exact dkx_genRecCheck_pre T hT h_pre mode fe p nested params tbl rd ms block
  have h5 := dkx_streamKCheck
  have h6 : DKX (@flushCaches RState) := IndRoute.dkx_flushCaches
  have h7 := IndRoute.dkx_bumpLGenN T
  have h8 := fun fe => dkx_streamRecsCheck T mode fe (h_sr mode fe)
  have h9 := dkx_checkBlockTables T
  letI : IndCtx RState := T.I
  intro q Q
  rw [checkBlockTail.eq_def]
  dkY

/-- **The block's tail, with the prefix binders discharged**;
only the stream's one-recursor check `h_sr` is left. -/
theorem dkx_checkBlockTail_sr (hT : KeepsExtTop T)
    (h_sr : ∀ mode fe rc g, DKX (@streamRecCheck RState T.I mode fe rc g))
    (mode : ConLeche.CheckMode) (block : List CInfoH) :
    ∀ (q : BlockPass) (Q : List ProjTableH), DKX (@checkBlockTail RState T.I mode block q Q) :=
  dkx_checkBlockTail T hT (Drv.DeclKeepPBClose.dkx_prefixBinders_closed T) h_sr mode block

end ConLecheX86.Compose.BelowTop.TailX
