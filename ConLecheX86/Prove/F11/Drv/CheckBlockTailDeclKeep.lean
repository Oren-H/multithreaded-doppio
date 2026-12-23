import ConLecheX86.Prove.F11.DgenDeclKeepA
import ConLecheX86.Prove.F11.Drv.CheckBlockDeclKeep
import ConLecheX86.Prove.F11.Drv.OpenPisDeclKeep
import ConLecheX86.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.Prove.F11.Drv.BlockDeclKeepShared
import ConLecheX86.Prove.F11.Drv.StreamRecCheckDeclKeep
import ConLecheX86.Prove.F11.Drv.StructProjTableDeclKeep
import ConLecheX86.Prove.F11.Drv.BlockFlagsDeclKeep
import ConLecheX86.Prove.F11.Drv.GenRecDeclKeepClose
import ConLecheX86.M4b.Proof.Install

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.Drv.DeclKeepTail

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.DeclKeepA (DK KeepsFlags)

variable (T : ConLecheX86.Prove.F11.TierI)

/-- **The closure tactic for `DK`**, the same shape as `dkb` in `DgenDeclKeepB` (whose own `dkb` is `local`
to that file): `pure`, `fail`, `bind`, the `if` splits and the `let`s, then the leaf facts given in the list,
tried by `exact`. -/
local syntax "dkT" ("[" term,* "]")? : tactic
local macro_rules
  | `(tactic| dkT) => `(tactic| dkT [])
  | `(tactic| dkT [$ts,*]) => do
    let mut alt ← `(Lean.Parser.Tactic.tacticSeq| fail "dkT: no rule")
    for t in ts.getElems.reverse do
      alt ← `(Lean.Parser.Tactic.tacticSeq| first | exact $t | $alt)
    `(tactic| repeat' (first
      | with_reducible exact DK.pure _
      | with_reducible exact DK.fail _
      | with_reducible refine DK.bind ?_ (fun _ => ?_)
      | dsimp only
      | split
      | $alt))

/-! ## `streamKCheck`: pure control, no hypothesis -/

/-- **The records' K flags against the block keep the words**, with no hypothesis: every arm of
`streamKCheck` either fails or recurses, and none of them reads or writes the store. -/
theorem dk_streamKCheck (p : BlockShape) :
    ∀ (rcs : List RecShape) (gs : List (CValH × TargetMajor × List Handle)),
      DK (streamKCheck (σ := RState) p rcs gs) := by
  intro rcs
  induction rcs with
  | nil =>
    intro gs
    rw [streamKCheck.eq_def]
    cases gs <;> exact DK.pure _
  | cons rc rcs ih =>
    intro gs
    rw [streamKCheck.eq_def]
    cases gs with
    | nil => exact DK.pure _
    | cons g gs => dkT [ih gs]

/-! ## Two steps that keep the whole state -/

/-- **`flushCaches` keeps the words**: it is `pure ()` in the working model. -/
theorem dk_flushCaches : DK (@flushCaches RState) := by
  rw [flushCaches.eq_def]
  exact DK.pure _

theorem dk_bumpLGenN (n : Nat) : DK (@bumpLGenN RState T.I n) := by
  intro σ v σ' h
  have h' : (Except.ok ((), Nat.repeat (@IndCtx.bumpGen RState T.I) n σ) : Except Exit (Unit × RState))
      = .ok (v, σ') := h
  cases h'
  have hs : ∀ (k : Nat) (s : RState),
      (Nat.repeat (@IndCtx.bumpGen RState T.I) k s).store = s.store := by
    intro k
    induction k with
    | zero => intro s; rfl
    | succ k ih =>
      intro s
      show (T.I.bumpGen (Nat.repeat (@IndCtx.bumpGen RState T.I) k s)).store = s.store
      rw [T.bumpGen_eq]
      exact ih s
  rw [hs n σ]
  try rfl

theorem dk_unwrapOr {α : Type} (o : Option α) (e : CheckError) :
    DK (@unwrapOr RState α o e) := by
  rw [unwrapOr.eq_def]
  cases o with
  | none => exact DK.fail _
  | some a => exact DK.pure _

/-! ## The three list walks: pure control over one leaf each -/

/-- **The projection tables' checks keep the words**, given it of one table's check. -/
theorem dk_checkBlockTables (fe : EnvV)
    (h : ∀ t, DK (@checkStructProjTable RState T.I t fe)) :
    ∀ (Q : List ProjTableH), DK (@checkBlockTables RState T.I fe Q) := by
  letI : IndCtx RState := T.I
  intro Q
  induction Q with
  | nil => rw [checkBlockTables.eq_def]; dkT
  | cons t rest ih => rw [checkBlockTables.eq_def]; dkT [h t, ih]

/-- **The members' index sorts keep the words**, given it of one member's field-sort walk and of the
telescope opening the walk is handed. -/
theorem dk_checkBlockIdxSorts (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape)
    (hop : ∀ n e i, DK (@openPisAtFvarsF RState T.I n e i))
    (hfs : ∀ a b c d e f g, DK (@checkStructFieldSortsI RState T.I mode fe a b c d e f g)) :
    ∀ (ms : List MemberShape), DK (@checkBlockIdxSorts RState T.I mode fe p ms) := by
  letI : IndCtx RState := T.I
  intro ms
  induction ms with
  | nil => rw [checkBlockIdxSorts.eq_def]; dkT
  | cons m rest ih =>
    rw [checkBlockIdxSorts.eq_def]
    dkT [hop _ _ _, dk_unwrapOr _ _, hfs _ _ _ _ _ _ _, ih]

theorem dk_streamRecsCheck (mode : ConLeche.CheckMode) (fe : EnvV)
    (h : ∀ rc g, DK (@streamRecCheck RState T.I mode fe rc g)) :
    ∀ (rcs : List RecShape) (gs : List (CValH × TargetMajor × List Handle)),
      DK (@streamRecsCheck RState T.I mode fe rcs gs) := by
  letI : IndCtx RState := T.I
  intro rcs
  induction rcs with
  | nil => intro gs; rw [streamRecsCheck.eq_def]; cases gs <;> dkT
  | cons rc rcs ih =>
    intro gs
    rw [streamRecsCheck.eq_def]
    cases gs with
    | nil => dkT
    | cons g gs => dkT [h rc g, ih gs]

/-! ## The two guards -/

/-- **The ordinary field bound keeps the words**: a `boundedProp` block runs the constructors' stage again,
every other block does nothing. -/
theorem dk_checkBlockBound (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape)
    (h : ∀ fe₀ fe' p' ms, DK (@checkBlockCtors RState T.I mode fe₀ fe' p' ms)) :
    DK (@checkBlockBound RState T.I mode fe p) := by
  letI : IndCtx RState := T.I
  rw [checkBlockBound.eq_def]
  dkT [h _ _ _ _]

/-- **The declared feature flags keep the words**: a block with no declared flags reads nothing; one with
flags asks `blockIsRec` and then the flags check. -/
theorem dk_checkBlockFlags (q : BlockPass)
    (hir : ∀ p, DK (@blockIsRec RState T.I p))
    (hfc : ∀ p isRec Ms fe, DK (@blockFlagsCheck RState T.I p isRec Ms fe)) :
    DK (@checkBlockFlags RState T.I q) := by
  letI : IndCtx RState := T.I
  rw [checkBlockFlags.eq_def]
  dkT [hir _, hfc _ _ _ _]

/-! ## `checkBlockRec` IS `genRecCheck` -/

theorem dk_checkBlockRec (hT : KeepsFlags T)
    (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (nested : Bool)
    (params : List Handle) (tbl : List NestCtorNf) (rd : ClassRead) (ms : List TargetMajor)
    (block : List CInfoH) :
    DK (@checkBlockRec RState T.I mode fe p nested params tbl rd ms block) := by
  letI : IndCtx RState := T.I
  rw [checkBlockRec.eq_def]
  exact ConLecheX86.Prove.F11.Drv.DeclKeepGRCClose.dk_genRecCheck_closed T hT
    mode fe p nested params tbl rd ms block

/-! ## The whole of `checkBlockTail` -/

theorem dk_checkBlockTail (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (block : List CInfoH) :
    ∀ (q : BlockPass) (Q : List ProjTableH), DK (@checkBlockTail RState T.I mode block q Q) := by
  letI : IndCtx RState := T.I
  intro q Q
  rw [checkBlockTail.eq_def]
  dkT [dk_checkBlockFlags T q (ConLecheX86.Prove.F11.Drv.DeclKeep.dk_blockIsRec T)
      (ConLecheX86.Prove.F11.Drv.DeclKeep.dk_blockFlagsCheck T),
    dk_checkBlockBound T mode _ _
      (ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_checkBlockCtors T hT mode),
    dk_checkBlockIdxSorts T mode _ _
      (ConLecheX86.Prove.F11.Drv.OpenPisDeclKeep.dk_openPisAtFvarsF T)
      (ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_checkStructFieldSortsI T hT mode _) _,
    dk_checkBlockRec T hT mode _ _ _ _ _ _ _ block,
    dk_streamKCheck _ _ _,
    dk_flushCaches,
    dk_bumpLGenN T _,
    dk_streamRecsCheck T mode _
      (ConLecheX86.Prove.F11.Drv.StreamRecKeep.dk_streamRecCheck T hT mode _) _ _,
    dk_checkBlockTables T _
      (ConLecheX86.Prove.F11.Drv.StructProjTableDeclKeep.dk_checkStructProjTable T _) _]

end ConLecheX86.Prove.F11.Drv.DeclKeepTail
