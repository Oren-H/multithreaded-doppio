import ConLecheX86.Prove.F11.Drv.IndGlueFresh202
import ConLecheX86.Prove.F11.Drv.CheckBlockTailDeclKeep
import ConLecheX86.Prove.F11.Drv.CheckBlockPassDeclKeepClose
import ConLecheX86.Prove.F11.Drv.ReduceMembersDeclKeep
import ConLecheX86.Prove.F11.Drv.BlockTablesDeclKeep

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ConLecheX86.Prove.F11.Drv.MissRecs

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv
open ConLecheX86.Prove.F11.Drv.CheckBlock (OvlX cbPost cbPost_bind cbPost_any cbPost_pure cbPost_fail)
open ConLecheX86.Prove.F11.DeclKeepA (DK KeepsFlags)

/-! ## The pass keeps the recursors -/

section Post

variable {σ : Type} [IndCtx σ]

theorem cbPost_and {α : Type} {x : AM σ α} {P Q : α → Prop} (h1 : cbPost x P) (h2 : cbPost x Q) :
    cbPost x (fun a => P a ∧ Q a) :=
  fun s a s' h => ⟨h1 s a s' h, h2 s a s' h⟩

/-- `withSort` sets the result sort and the `Prop` bit and nothing else. -/
theorem withSort_recs (p : BlockShape) (s : Handle) :
    cbPost (p.withSort s : AM σ BlockShape) (fun p' => p'.recs = p.recs) := by
  unfold BlockShape.withSort
  refine cbPost_bind (cbPost_any _) fun z _ => ?_
  refine cbPost_bind (cbPost_any _) fun eq _ => ?_
  exact cbPost_pure rfl

/-- The formers' stage hands back the block at its sort, with the same recursors. -/
theorem checkBlockInds_recs (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (isRec : Bool) :
    cbPost (checkBlockInds mode fe p isRec : AM σ _) (fun r => r.2.recs = p.recs) := by
  unfold checkBlockInds
  split
  · exact cbPost_fail _ _
  · dsimp only
    refine cbPost_bind (cbPost_any _) ?_
    rintro ⟨cvTa₀, s₀⟩ -
    dsimp only
    refine cbPost_bind (cbPost_any _) fun cvs _ => ?_
    refine cbPost_bind (cbPost_any _) fun _ _ => ?_
    refine cbPost_bind (withSort_recs p s₀) fun p₁ h => ?_
    refine cbPost_bind (cbPost_any _) fun fe₁ _ => ?_
    exact cbPost_pure h

end Post

/-! ## The miss, along the chain -/

section Miss

variable [X86WP.XHost]

/-- **A miss at a grown view is a miss at the view it grew from**, for a whole run: `findV_of_ovlX` pointwise. -/
theorem MissIn.descend {α : Type} {V V' : EnvV} (h : OvlX V V') {ns : List Handle} {x : AM RState α}
    (hm : MissIn V' ns x) : MissIn V ns x :=
  fun s a s' hr n hn => findV_of_ovlX h (hm s a s' hr n hn)

variable (T : TierI)
  (hccv : ∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (s s' : RState) (u : Unit),
    T.I.checkConstantVal V cv aO aR aS s = .ok (u, s') →
      (V.findV s.store cv.name).isSome = false)
  (hkf : KeepsFlags T)

include hccv hkf in
theorem missIn_classStreamRecs (mode : ConLeche.CheckMode) (fe : EnvV) :
    ∀ rcs : List RecShape,
      MissIn fe (rcs.map (·.cvR.name)) (@classStreamRecs RState T.I mode fe rcs)
  | [] => MissIn.nil _ _
  | rc :: rcs => by
    unfold classStreamRecs
    exact MissIn.bind (ConLecheX86.Prove.F11.DeclKeepA.dk_checkConstantVal T hkf mode fe rc.cvR false false false)
      (MissIn.ccv T hccv mode fe rc.cvR false false false)
      (fun _ => MissIn.bind_left (missIn_classStreamRecs mode fe rcs))

include hccv hkf in
/-- **The generated recursors' stage**: `targetRecPins` and then the
stream's recursors' checks, at the stage's own view. -/
theorem missIn_checkBlockRec (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (nested : Bool)
    (params : List Handle) (tbl : List NestCtorNf) (rd : ClassRead) (ms : List TargetMajor)
    (block : List CInfoH) :
    MissIn fe (p.recs.map (·.cvR.name))
      (@checkBlockRec RState T.I mode fe p nested params tbl rd ms block) := by
  unfold checkBlockRec genRecCheck
  refine MissIn.bind_right (ConLecheX86.Prove.F11.DeclKeepA.dk_targetRecPins T p block) fun _ => ?_
  exact MissIn.bind_left (missIn_classStreamRecs T hccv hkf mode fe p.recs)

include hccv hkf in
/-- **The tail**: the flags, the bound and the index sorts keep the words; the
recursors' stage runs at the constructors' view `consBlockCtors .. q.env1`, which descends to `q.env1`. -/
theorem missIn_checkBlockTail (mode : ConLeche.CheckMode) (block : List CInfoH) (q : BlockPass)
    (Q : List ProjTableH) :
    MissIn q.env1 (q.p.recs.map (·.cvR.name)) (@checkBlockTail RState T.I mode block q Q) := by
  unfold checkBlockTail
  dsimp only
  refine MissIn.bind_right (DeclKeepTail.dk_checkBlockFlags T q (DeclKeep.dk_blockIsRec T)
    (DeclKeep.dk_blockFlagsCheck T)) fun _ => ?_
  refine MissIn.bind_right (DeclKeepTail.dk_checkBlockBound T mode _ _
    (DeclKeepShared.dk_checkBlockCtors T hkf mode)) fun _ => ?_
  refine MissIn.bind_right (DeclKeepTail.dk_checkBlockIdxSorts T mode _ _
    (OpenPisDeclKeep.dk_openPisAtFvarsF T)
    (DeclKeepShared.dk_checkStructFieldSortsI T hkf mode _) _) fun _ => ?_
  refine MissIn.bind_right (DgenDeclKeepC.dk_bumpLGenN T _) fun _ => ?_
  refine MissIn.bind_right DeclKeepTail.dk_flushCaches fun _ => ?_
  refine MissIn.bind_left ?_
  exact MissIn.descend (CheckBlock.consBlockCtors_ovl q.p.nP q.p.ctorGroups q.env1)
    (missIn_checkBlockRec T hccv hkf mode _ q.p _ q.params q.tbl q.rd q.cls block)

end Miss

end ConLecheX86.Prove.F11.Drv.MissRecs
