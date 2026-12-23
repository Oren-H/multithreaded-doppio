import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.Prove.F11.BelowKeep.DK
import ConLecheX86.F2.Compose.BelowTop.Leaves
import ConLecheX86.Compose.BelowTop.TailX

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.DKA

namespace ConLecheX86.F2.Compose.BelowTop.TailX

variable (T : ConLecheX86.F2.Prove.F11.TierI)

theorem dkx_streamRecsCheck (mode : ConLeche.CheckMode) (fe : EnvV)
    (h : ∀ rc g, DKX (@streamRecCheckF2 RState T.I mode fe rc g)) :
    ∀ (rcs : List RecShape) (gs : List (CValH × TargetMajor × List Handle)),
      DKX (@streamRecsCheckF2 RState T.I mode fe rcs gs) := by
  letI : IndCtx RState := T.I
  intro rcs
  induction rcs with
  | nil => intro gs; rw [streamRecsCheckF2.eq_def]; cases gs <;> dkY
  | cons rc rcs ih =>
    intro gs
    rw [streamRecsCheckF2.eq_def]
    cases gs with
    | nil => dkY
    | cons g gs => dkY

/-! ## The other parts of the block's tail -/

theorem checkBlockTablesF2_nil {σ : Type} [IndCtx σ] (fe : EnvV) :
    (checkBlockTablesF2 fe [] : AM σ Unit) = pure () := rfl

theorem checkBlockTablesF2_cons {σ : Type} [IndCtx σ] (fe : EnvV) (t : ProjTableH) (rest : List ProjTableH) :
    (checkBlockTablesF2 fe (t :: rest) : AM σ Unit) =
      (do checkStructProjTableF2 t fe; checkBlockTablesF2 fe rest) := rfl

theorem checkBlockIdxSortsF2_nil {σ : Type} [IndCtx σ] (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) :
    (checkBlockIdxSortsF2 mode fe p [] : AM σ Unit) = pure () := rfl

theorem checkBlockIdxSortsF2_cons {σ : Type} [IndCtx σ] (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape)
    (ms : MemberShape) (rest : List MemberShape) :
    (checkBlockIdxSortsF2 mode fe p (ms :: rest) : AM σ Unit) =
      (do
        let __do_lift ← openPisAtFvarsFF2 (p.nP + ms.nIdx) ms.cvT.type 0
        let tq ← unwrapOr __do_lift (CheckError.internal "direct rec: type former telescope")
        checkStructFieldSortsIF2 mode fe true false p.resSort p.nP (List.drop p.nP tq.fst) [] ms.nIdx
        checkBlockIdxSortsF2 mode fe p rest) := rfl

theorem dkx_genRecCheck_pre (C : Leaves T)
    (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (nestedBit : Bool)
    (params : List Handle) (tbl : List NestCtorNf) (rd : ClassRead) (ms : List TargetMajor)
    (block : List CInfoH) :
    DKX (@genRecCheckF2 RState T.I mode fe p nestedBit params tbl rd ms block) :=
  C.genRecCheckF2 C.classesCtorsF2 C.prefixBinders_closedF2 C.classRecTysOkF2
    (C.classRecsRulesOkF2 C.allLevelParamsDefined C.constsResolveFFastF2 C.classGenRuleF2)
    mode fe p nestedBit params tbl rd ms block

theorem dkx_checkBlockTables (C : Leaves T) (fe : EnvV) :
    ∀ (Q : List ProjTableH), DKX (@checkBlockTablesF2 RState T.I fe Q) := by
  have h := C.checkStructProjTableF2 fe
  letI : IndCtx RState := T.I
  intro Q
  induction Q with
  | nil => rw [checkBlockTablesF2_nil]; dkY
  | cons t rest ih => rw [checkBlockTablesF2_cons]; dkY

theorem dkx_checkBlockIdxSorts (C : Leaves T) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) :
    ∀ (ms : List MemberShape), DKX (@checkBlockIdxSortsF2 RState T.I mode fe p ms) := by
  have hop := C.openPisAtFvarsFF2
  have hfs := C.checkStructFieldSortsIF2 mode fe
  have hu : ∀ {α : Type} (o : Option α) (e : CheckError), DKX (unwrapOr (σ := RState) o e) :=
    fun o e => Shared.dkx_unwrapOr o e
  letI : IndCtx RState := T.I
  intro ms
  induction ms with
  | nil => rw [checkBlockIdxSortsF2_nil]; dkY
  | cons m rest ih => rw [checkBlockIdxSortsF2_cons]; dkY

theorem dkx_checkBlockBound (C : Leaves T) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) :
    DKX (@checkBlockBoundF2 RState T.I mode fe p) := by
  have h := C.checkBlockCtorsF2 mode
  letI : IndCtx RState := T.I
  rw [checkBlockBoundF2.eq_def]
  dkY

theorem dkx_checkBlockFlags (C : Leaves T) (q : BlockPass) : DKX (@checkBlockFlags RState T.I q) := by
  have hir := C.blockIsRec
  have hfc := C.blockFlagsCheck
  letI : IndCtx RState := T.I
  rw [checkBlockFlags.eq_def]
  dkY

theorem dkx_checkBlockTail (C : Leaves T) (mode : ConLeche.CheckMode) (block : List CInfoH) :
    ∀ (q : BlockPass) (Q : List ProjTableH), DKX (@checkBlockTailF2 RState T.I mode block q Q) := by
  have h1 := dkx_checkBlockFlags T C
  have h2 := dkx_checkBlockBound T C mode
  have h3 := dkx_checkBlockIdxSorts T C mode
  have h4 : ∀ fe p nested params tbl rd ms,
      DKX (@checkBlockRecF2 RState T.I mode fe p nested params tbl rd ms block) := by
    intro fe p nested params tbl rd ms
    letI : IndCtx RState := T.I
    rw [checkBlockRecF2.eq_def]
    exact dkx_genRecCheck_pre T C mode fe p nested params tbl rd ms block
  have h5 := ConLecheX86.Compose.BelowTop.TailX.dkx_streamKCheck
  have h6 : DKX (@flushCaches RState) := IndRoute.dkx_flushCaches
  have h7 := C.bumpLGenN
  have h8 := fun fe => dkx_streamRecsCheck T mode fe (C.streamRecCheckF2 mode fe)
  have h9 := dkx_checkBlockTables T C
  letI : IndCtx RState := T.I
  intro q Q
  rw [checkBlockTailF2.eq_def]
  dkY

theorem dkx_checkBlockTail_sr (C : Leaves T) (mode : ConLeche.CheckMode) (block : List CInfoH) :
    ∀ (q : BlockPass) (Q : List ProjTableH), DKX (@checkBlockTailF2 RState T.I mode block q Q) :=
  dkx_checkBlockTail T C mode block

end ConLecheX86.F2.Compose.BelowTop.TailX
