import ConLecheX86.F2.Prove.F11.Drv.FreshCtors33
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockModel

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.Drv.CheckBlock (cbPost cbPost_bind cbPost_any cbPost_pure)

namespace ConLecheX86.F2.Prove.F11.Drv.MissRecs

section Post

variable {σ : Type} [IndCtx σ]

theorem checkBlockPass_recs (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (isRec : Bool) :
    cbPost (checkBlockPassOnceF2 mode fe p isRec : AM σ BlockPass) (fun q => q.p.recs = p.recs) := by
  unfold checkBlockPassOnceF2
  refine cbPost_bind (ConLecheX86.Prove.F11.Drv.MissRecs.checkBlockInds_recsF2 mode fe p isRec) ?_
  rintro ⟨fe₁, p₁⟩ h
  dsimp only at h ⊢
  refine cbPost_bind (cbPost_any _) fun _ _ => ?_
  refine cbPost_bind (cbPost_any _) fun _ _ => ?_
  refine cbPost_bind (cbPost_any _) ?_
  rintro ⟨ctx, holes⟩ -
  dsimp only
  refine cbPost_bind (cbPost_any _) ?_
  rintro ⟨rd, ms⟩ -
  dsimp only
  refine cbPost_bind (cbPost_any _) ?_
  rintro ⟨outs, pos⟩ -
  dsimp only
  refine cbPost_bind (cbPost_any _) fun seeds _ => ?_
  refine cbPost_bind (cbPost_any _) fun ns _ => ?_
  exact cbPost_pure h

end Post

variable [X86WP.XHost]

theorem missIn_recs (T : ConLecheX86.F2.Prove.F11.TierI)
    (hccv : ∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (s s' : RState) (u : Unit),
      T.I.checkConstantVal V cv aO aR aS s = .ok (u, s') →
        (V.findV s.store cv.name).isSome = false)
    (hkf : ConLecheX86.Prove.F11.DeclKeepA.KeepsFlagsF2 T) (mode : ConLeche.CheckMode)
    (fe : EnvV) (blk : List CInfoH) (p : BlockShape) :
    ConLecheX86.F2.Prove.F11.Drv.MissIn fe (p.recs.map (·.cvR.name))
      (@ConLecheX86.F2.Prove.F11.Drv.checkBlockQ RState T.I mode fe blk p) := by
  unfold ConLecheX86.F2.Prove.F11.Drv.checkBlockQ
  refine ConLecheX86.F2.Prove.F11.Drv.MissIn.ite (ConLecheX86.F2.Prove.F11.Drv.MissIn.fail T _ _ _) ?_
  refine ConLecheX86.F2.Prove.F11.Drv.MissIn.bind_right (ConLecheX86.Prove.F11.DeclKeepA.dk_pinBoolTrueF2 T)
    fun bt => ?_
  refine ConLecheX86.F2.Prove.F11.Drv.MissIn.bind_right (ConLecheX86.Prove.F11.DeclKeepA.dk_pinBoolFalseF2 T)
    fun bf => ?_
  refine ConLecheX86.F2.Prove.F11.Drv.MissIn.ite (ConLecheX86.F2.Prove.F11.Drv.MissIn.fail T _ _ _) ?_
  refine ConLecheX86.F2.Prove.F11.Drv.MissIn.bind_right
    (ConLecheX86.Prove.F11.Drv.DeclKeepRM.dk_reduceMembersF2 T hkf mode fe p.nP _) fun ms => ?_
  refine ConLecheX86.F2.Prove.F11.Drv.MissIn.bind_right (ConLecheX86.Prove.F11.DeclKeepA.DK.pure _) fun _ => ?_
  refine ConLecheX86.F2.Prove.F11.Drv.MissIn.bind_right (ConLecheX86.Prove.F11.Drv.DeclKeep.dk_blockIsRecF2 T p)
    fun isRec => ?_
  refine ConLecheX86.F2.Prove.F11.Drv.MissIn.bind_right_post
    (ConLecheX86.F2.Prove.F11.Drv.DeclKeepCBFree.dk_checkBlockPass_closed T hkf mode fe _ isRec)
    (@ConLecheX86.Prove.F11.Drv.MissRecs.cbPost_and RState T.I _ _ _ _
      (@ConLecheX86.F2.Prove.F11.Drv.CheckBlock.checkBlockPass_post RState T.I mode fe _ isRec)
      (@checkBlockPass_recs RState T.I mode fe _ isRec)) fun q hq => ?_
  refine ConLecheX86.F2.Prove.F11.Drv.MissIn.bind_right
    (ConLecheX86.Prove.F11.Drv.BlockTablesKeep.dk_blockTablesF2 T p p.projMembers) fun o => ?_
  refine ConLecheX86.F2.Prove.F11.Drv.MissIn.bind_right (ConLecheX86.Prove.F11.Drv.DeclKeep.dk_unwrapOr _ _)
    fun Q => ?_
  refine ConLecheX86.F2.Prove.F11.Drv.MissIn.bind_left ?_
  have h := ConLecheX86.F2.Prove.F11.Drv.FreshCtors33.MissIn.descend hq.1
    (ConLecheX86.Prove.F11.Drv.MissRecs.missIn_checkBlockTailF2 T hccv hkf mode blk q Q)
  rw [hq.2] at h
  exact h

end ConLecheX86.F2.Prove.F11.Drv.MissRecs
