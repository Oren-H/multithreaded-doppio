import ConLecheX86.F2.Prove.F11.Drv.FreshCtors33
import ConLecheX86.Prove.F11.Drv.FreshCtorsGrown33

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F11.Drv.FreshCtorsGrown33

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.Drv.FreshCtorsGrown33 (MissInX MissInX.of_missIn MissInX.mono MissInX.names
  MissInX.bind_left MissInX.bind_right MissInX.bind_right_post MissInX.ite MissInX.fail rmrel_declared)

/-! ## A post of `checkBlockIndsF2` that keeps its `consBlockInds` run -/

section Posts

variable {σ : Type} [IndCtx σ]

theorem checkBlockInds_post_run (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (isRec : Bool) :
    ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost (checkBlockIndsF2 mode fe p isRec : AM σ _)
      (fun r => r.2.members = p.members ∧ ∃ (p₁ : BlockShape) (t t' : σ),
        consBlockInds p₁ isRec (p.members.map (·.declared)) 0 fe t = .ok (r.1, t')) := by
  unfold checkBlockIndsF2
  split
  · exact ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_fail _ _
  · rename_i ms₀ rest heq
    dsimp only
    refine ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_bind
      (ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_any _) ?_
    rintro ⟨cvTa₀, s₀⟩ -
    dsimp only
    refine ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_bind
      (ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_any _) fun cvs _ => ?_
    refine ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_bind
      (ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_any _) fun _ _ => ?_
    refine ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_bind
      (ConLecheX86.Prove.F11.Drv.FreshCtors33.withSort_membersF2 p s₀) fun p₁ hp₁ => ?_
    refine ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_bind
      (Q := fun fe₁ => ∃ (t t' : σ), consBlockInds p₁ isRec (p.members.map (·.declared)) 0 fe t = .ok (fe₁, t'))
      (fun s a s' hr => ⟨s, s', by first | exact hr | (rw [heq]; exact hr) | (rw [heq] at hr; exact hr)⟩)
      fun fe₁ h => ?_
    exact ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_pure ⟨hp₁, p₁, h⟩

end Posts

variable [X86WP.XHost]

/-! ## The walk, keeping the grown view -/

theorem missInX_checkBlockPass_ctors (T : ConLecheX86.F2.Prove.F11.TierI)
    (hccv : ∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (s s' : RState) (u : Unit),
      T.I.checkConstantVal V cv aO aR aS s = .ok (u, s') →
        (V.findV s.store cv.name).isSome = false)
    (hkf : ConLecheX86.Prove.F11.DeclKeepA.KeepsFlagsF2 T) (mode : ConLeche.CheckMode)
    (fe : EnvV) (p : BlockShape) (isRec : Bool) :
    MissInX (fun V => ∃ (p₁ : BlockShape) (t t' : RState),
        @consBlockInds RState T.I p₁ isRec (p.members.map (·.declared)) 0 fe t = .ok (V, t'))
      (p.allCtors.map (·.1.name)) (@checkBlockPassOnceF2 RState T.I mode fe p isRec) := by
  unfold checkBlockPassOnceF2
  refine MissInX.bind_right_post
    (ConLecheX86.Prove.F11.Drv.DkInds.dk_checkBlockIndsF2 T hkf mode fe p isRec)
    (@checkBlockInds_post_run RState T.I mode fe p isRec) ?_
  rintro ⟨fe₁, p₁⟩ ⟨hmem, hrun⟩
  dsimp only at hmem hrun ⊢
  refine MissInX.bind_right (ConLecheX86.Prove.F11.DeclKeepA.DK.pure _) fun _ => ?_
  refine MissInX.bind_left ?_
  rw [← ConLecheX86.Prove.F11.Drv.FreshCtors33.allCtors_of_members hmem]
  exact MissInX.of_missIn hrun
    (ConLecheX86.Prove.F11.Drv.FreshCtors33.missIn_checkBlockCtorsF2 T hccv hkf mode fe₁ fe₁ p₁ p₁.members)

theorem missIn_ctors_grown (T : ConLecheX86.F2.Prove.F11.TierI)
    (hccv : ∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (s s' : RState) (u : Unit),
      T.I.checkConstantVal V cv aO aR aS s = .ok (u, s') →
        (V.findV s.store cv.name).isSome = false)
    (hkf : ConLecheX86.Prove.F11.DeclKeepA.KeepsFlagsF2 T) (mode : ConLeche.CheckMode)
    (fe : EnvV) (blk : List CInfoH) (p : BlockShape) :
    MissInX (fun V => ∃ (p₁ : BlockShape) (isRec : Bool) (t t' : RState),
        @consBlockInds RState T.I p₁ isRec (p.members.map (·.declared)) 0 fe t = .ok (V, t'))
      (p.allCtors.map (·.1.name)) (@ConLecheX86.F2.Prove.F11.Drv.checkBlockQ RState T.I mode fe blk p) := by
  unfold ConLecheX86.F2.Prove.F11.Drv.checkBlockQ
  refine MissInX.ite (MissInX.fail _ _ _) ?_
  refine MissInX.bind_right (ConLecheX86.Prove.F11.DeclKeepA.dk_pinBoolTrueF2 T) fun bt => ?_
  refine MissInX.bind_right (ConLecheX86.Prove.F11.DeclKeepA.dk_pinBoolFalseF2 T) fun bf => ?_
  refine MissInX.ite (MissInX.fail _ _ _) ?_
  refine MissInX.bind_right_post
    (ConLecheX86.Prove.F11.Drv.DeclKeepRM.dk_reduceMembersF2 T hkf mode fe p.nP p.members)
    (@ConLecheX86.F2.Prove.F11.Drv.CheckBlock.reduceMembers_post RState T.I mode fe p.nP p.members)
    fun ms hrel => ?_
  refine MissInX.bind_right (ConLecheX86.Prove.F11.DeclKeepA.DK.pure _) fun _ => ?_
  refine MissInX.bind_right (ConLecheX86.Prove.F11.Drv.DeclKeep.dk_blockIsRecF2 T p) fun isRec => ?_
  refine MissInX.bind_left ?_
  have hc : ({ p with members := ms } : BlockShape).allCtors = p.allCtors := by
    unfold BlockShape.allCtors
    exact congrArg List.flatten (ConLecheX86.Prove.F11.Drv.FreshCtors33.rmrel_ctors hrel)
  have hd : ({ p with members := ms } : BlockShape).members.map (·.declared) = p.members.map (·.declared) :=
    rmrel_declared hrel
  refine MissInX.names (MissInX.mono
    (missInX_checkBlockPass_ctors T hccv hkf mode fe { p with members := ms } isRec) ?_) (by rw [hc])
  rintro V ⟨p₁, t, t', hr⟩
  exact ⟨p₁, isRec, t, t', hd ▸ hr⟩

theorem ctors_miss_grown (T : ConLecheX86.F2.Prove.F11.TierI)
    (hccv : ∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (s s' : RState) (u : Unit),
      T.I.checkConstantVal V cv aO aR aS s = .ok (u, s') →
        (V.findV s.store cv.name).isSome = false)
    (hkf : ConLecheX86.Prove.F11.DeclKeepA.KeepsFlagsF2 T) (mode : ConLeche.CheckMode)
    (fe : EnvV) (blk : List CInfoH) (p : BlockShape) :
    ∀ (s : RState) (Q : List ProjTableH) (s' : RState),
      @ConLecheX86.F2.Prove.F11.Drv.checkBlockQ RState T.I mode fe blk p s = .ok (Q, s') →
      ∃ (fe₁ : EnvV) (p₁ : BlockShape) (isRec : Bool) (t t' : RState),
        @consBlockInds RState T.I p₁ isRec (p.members.map (·.declared)) 0 fe t = .ok (fe₁, t') ∧
        ∀ n ∈ p.allCtors.map (·.1.name), (fe₁.findV s.store n).isSome = false := by
  intro s Q s' hr
  obtain ⟨V, ⟨p₁, isRec, t, t', hc⟩, hm⟩ := missIn_ctors_grown T hccv hkf mode fe blk p s Q s' hr
  exact ⟨V, p₁, isRec, t, t', hc, hm⟩

end ConLecheX86.F2.Prove.F11.Drv.FreshCtorsGrown33
