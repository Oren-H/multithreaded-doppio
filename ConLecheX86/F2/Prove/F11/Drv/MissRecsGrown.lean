import ConLecheX86.F2.Prove.F11.Drv.MissRecs
import ConLecheX86.F2.Prove.F11.Drv.FreshCtorsGrown33
import ConLecheX86.Prove.F11.Drv.MissRecsGrown

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ConLecheX86.F2.Prove.F11.Drv.MissRecsGrown

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.Drv.FreshCtorsGrown33 (MissInX MissInX.of_missIn MissInX.bind_left
  MissInX.bind_right MissInX.bind_right_post MissInX.ite MissInX.fail)

variable [X86WP.XHost]

theorem missIn_checkBlockTail_grown (T : ConLecheX86.F2.Prove.F11.TierI)
    (hccv : ∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (s s' : RState) (u : Unit),
      T.I.checkConstantVal V cv aO aR aS s = .ok (u, s') →
        (V.findV s.store cv.name).isSome = false)
    (hkf : ConLecheX86.Prove.F11.DeclKeepA.KeepsFlagsF2 T) (mode : ConLeche.CheckMode)
    (block : List CInfoH) (q : BlockPass) (Q : List ProjTableH) :
    ConLecheX86.F2.Prove.F11.Drv.MissIn (consBlockCtors q.p.nP q.p.ctorGroups q.env1)
      (q.p.recs.map (·.cvR.name)) (@checkBlockTailF2 RState T.I mode block q Q) := by
  unfold checkBlockTailF2
  dsimp only
  refine ConLecheX86.F2.Prove.F11.Drv.MissIn.bind_right
    (ConLecheX86.Prove.F11.Drv.DeclKeepTail.dk_checkBlockFlagsF2 T q
      (ConLecheX86.Prove.F11.Drv.DeclKeep.dk_blockIsRecF2 T)
      (ConLecheX86.Prove.F11.Drv.DeclKeep.dk_blockFlagsCheckF2 T)) fun _ => ?_
  refine ConLecheX86.F2.Prove.F11.Drv.MissIn.bind_right
    (ConLecheX86.Prove.F11.Drv.DeclKeepTail.dk_checkBlockBoundF2 T mode _ _
      (ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_checkBlockCtorsF2 T hkf mode)) fun _ => ?_
  refine ConLecheX86.F2.Prove.F11.Drv.MissIn.bind_right
    (ConLecheX86.Prove.F11.Drv.DeclKeepTail.dk_checkBlockIdxSortsF2 T mode _ _
      (ConLecheX86.Prove.F11.Drv.OpenPisDeclKeep.dk_openPisAtFvarsFF2 T)
      (ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_checkStructFieldSortsIF2 T hkf mode _) _) fun _ => ?_
  refine ConLecheX86.F2.Prove.F11.Drv.MissIn.bind_right
    (ConLecheX86.Prove.F11.DgenDeclKeepC.dk_bumpLGenNF2 T _) fun _ => ?_
  refine ConLecheX86.F2.Prove.F11.Drv.MissIn.bind_right
    ConLecheX86.Prove.F11.Drv.DeclKeepTail.dk_flushCaches fun _ => ?_
  refine ConLecheX86.F2.Prove.F11.Drv.MissIn.bind_left ?_
  exact ConLecheX86.Prove.F11.Drv.MissRecs.missIn_checkBlockRecF2 T hccv hkf mode _ q.p _ q.params q.tbl q.rd
    q.cls block

def GrownRecView (T : ConLecheX86.F2.Prove.F11.TierI) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape)
    (V : EnvV) : Prop :=
  ∃ (s0 : RState) (ms : List MemberShape) (s0' : RState),
    @reduceMembersF2 RState T.I mode fe p.nP p.members s0 = .ok (ms, s0') ∧
    ∃ (isRec : Bool) (s1 : RState) (q : BlockPass) (s2 : RState),
      @checkBlockPassOnceF2 RState T.I mode fe { p with members := ms } isRec s1 = .ok (q, s2) ∧
      V = consBlockCtors q.p.nP q.p.ctorGroups q.env1

theorem missInX_recs_grown (T : ConLecheX86.F2.Prove.F11.TierI)
    (hccv : ∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (s s' : RState) (u : Unit),
      T.I.checkConstantVal V cv aO aR aS s = .ok (u, s') →
        (V.findV s.store cv.name).isSome = false)
    (hkf : ConLecheX86.Prove.F11.DeclKeepA.KeepsFlagsF2 T) (mode : ConLeche.CheckMode)
    (fe : EnvV) (blk : List CInfoH) (p : BlockShape) :
    MissInX (GrownRecView T mode fe p) (p.recs.map (·.cvR.name))
      (@ConLecheX86.F2.Prove.F11.Drv.checkBlockQ RState T.I mode fe blk p) := by
  unfold ConLecheX86.F2.Prove.F11.Drv.checkBlockQ
  refine MissInX.ite (MissInX.fail _ _ _) ?_
  refine MissInX.bind_right (ConLecheX86.Prove.F11.DeclKeepA.dk_pinBoolTrueF2 T) fun bt => ?_
  refine MissInX.bind_right (ConLecheX86.Prove.F11.DeclKeepA.dk_pinBoolFalseF2 T) fun bf => ?_
  refine MissInX.ite (MissInX.fail _ _ _) ?_
  refine MissInX.bind_right_post
    (ConLecheX86.Prove.F11.Drv.DeclKeepRM.dk_reduceMembersF2 T hkf mode fe p.nP p.members)
    (@ConLecheX86.Prove.F11.Drv.MissRecsGrown.cbPost_run RState T.I _ _) fun ms hred => ?_
  obtain ⟨s0, s0', hred⟩ := hred
  refine MissInX.bind_right (ConLecheX86.Prove.F11.DeclKeepA.DK.pure _) fun _ => ?_
  refine MissInX.bind_right (ConLecheX86.Prove.F11.Drv.DeclKeep.dk_blockIsRecF2 T p) fun isRec => ?_
  refine MissInX.bind_right_post
    (ConLecheX86.F2.Prove.F11.Drv.DeclKeepCBFree.dk_checkBlockPass_closed T hkf mode fe _ isRec)
    (@ConLecheX86.Prove.F11.Drv.MissRecs.cbPost_and RState T.I _ _ _ _
      (@ConLecheX86.Prove.F11.Drv.MissRecsGrown.cbPost_run RState T.I _ _)
      (@ConLecheX86.F2.Prove.F11.Drv.MissRecs.checkBlockPass_recs RState T.I mode fe _ isRec)) fun q hq => ?_
  obtain ⟨⟨s1, s2, hpass⟩, hrecs⟩ := hq
  refine MissInX.bind_right
    (ConLecheX86.Prove.F11.Drv.BlockTablesKeep.dk_blockTablesF2 T p p.projMembers) fun o => ?_
  refine MissInX.bind_right (ConLecheX86.Prove.F11.Drv.DeclKeep.dk_unwrapOr _ _) fun Q => ?_
  refine MissInX.bind_left ?_
  have h := missIn_checkBlockTail_grown T hccv hkf mode blk q Q
  rw [hrecs] at h
  exact MissInX.of_missIn ⟨s0, ms, s0', hred, isRec, s1, q, s2, hpass, rfl⟩ h

theorem missGrown_recs (T : ConLecheX86.F2.Prove.F11.TierI)
    (hccv : ∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (s s' : RState) (u : Unit),
      T.I.checkConstantVal V cv aO aR aS s = .ok (u, s') →
        (V.findV s.store cv.name).isSome = false)
    (hkf : ConLecheX86.Prove.F11.DeclKeepA.KeepsFlagsF2 T) (mode : ConLeche.CheckMode)
    (fe : EnvV) (blk : List CInfoH) (p : BlockShape) :
    ∀ (s : RState) (Q : List ProjTableH) (s' : RState),
      @ConLecheX86.F2.Prove.F11.Drv.checkBlockQ RState T.I mode fe blk p s = .ok (Q, s') →
      ∃ (s0 : RState) (ms : List MemberShape) (s0' : RState),
        @reduceMembersF2 RState T.I mode fe p.nP p.members s0 = .ok (ms, s0') ∧
      ∃ (isRec : Bool) (s1 : RState) (q : BlockPass) (s2 : RState),
        @checkBlockPassOnceF2 RState T.I mode fe { p with members := ms } isRec s1 = .ok (q, s2) ∧
      ∀ n ∈ p.recs.map (·.cvR.name),
        ((consBlockCtors q.p.nP q.p.ctorGroups q.env1).findV s.store n).isSome = false := by
  intro s Q s' hr
  obtain ⟨V, ⟨s0, ms, s0', hred, isRec, s1, q, s2, hpass, rfl⟩, hm⟩ :=
    missInX_recs_grown T hccv hkf mode fe blk p s Q s' hr
  exact ⟨s0, ms, s0', hred, isRec, s1, q, s2, hpass, hm⟩

end ConLecheX86.F2.Prove.F11.Drv.MissRecsGrown
