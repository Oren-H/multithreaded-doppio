import ConLecheX86.F2.Prove.F11.Drv.CheckBlockDeclKeepPremFree
import ConLecheX86.F2.Prove.F11.Drv.IndGlueFresh202

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.Drv.FreshCtors33

variable [X86WP.XHost]

/-- A miss at a grown view is a miss at the view it grew from. -/
theorem MissIn.descend {α : Type} {V V' : EnvV} {ns : List Handle} {x : AM RState α}
    (h : ConLecheX86.Prove.F11.Drv.CheckBlock.OvlX V V') (hm : ConLecheX86.F2.Prove.F11.Drv.MissIn V' ns x) :
    ConLecheX86.F2.Prove.F11.Drv.MissIn V ns x :=
  fun s a s' hr n hn => ConLecheX86.F2.Prove.F11.Drv.findV_of_ovlX h (hm s a s' hr n hn)

theorem missIn_checkBlockPass_ctors (T : ConLecheX86.F2.Prove.F11.TierI)
    (hccv : ∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (s s' : RState) (u : Unit),
      T.I.checkConstantVal V cv aO aR aS s = .ok (u, s') →
        (V.findV s.store cv.name).isSome = false)
    (hkf : ConLecheX86.Prove.F11.DeclKeepA.KeepsFlagsF2 T) (mode : ConLeche.CheckMode)
    (fe : EnvV) (p : BlockShape) (isRec : Bool) :
    ConLecheX86.F2.Prove.F11.Drv.MissIn fe (p.allCtors.map (·.1.name))
      (@checkBlockPassOnceF2 RState T.I mode fe p isRec) := by
  unfold checkBlockPassOnceF2
  refine ConLecheX86.F2.Prove.F11.Drv.MissIn.bind_right_post
    (ConLecheX86.Prove.F11.Drv.DkInds.dk_checkBlockIndsF2 T hkf mode fe p isRec)
    (@ConLecheX86.Prove.F11.Drv.FreshCtors33.checkBlockInds_post_membersF2 RState T.I mode fe p isRec) ?_
  rintro ⟨fe₁, p₁⟩ ⟨hov, hmem⟩
  dsimp only at hov hmem ⊢
  refine ConLecheX86.F2.Prove.F11.Drv.MissIn.bind_right (ConLecheX86.Prove.F11.DeclKeepA.DK.pure _) fun _ => ?_
  refine ConLecheX86.F2.Prove.F11.Drv.MissIn.bind_left ?_
  rw [← ConLecheX86.Prove.F11.Drv.FreshCtors33.allCtors_of_members hmem]
  exact MissIn.descend hov
    (ConLecheX86.Prove.F11.Drv.FreshCtors33.missIn_checkBlockCtorsF2 T hccv hkf mode fe₁ fe₁ p₁ p₁.members)

theorem missIn_ctors (T : ConLecheX86.F2.Prove.F11.TierI)
    (hccv : ∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (s s' : RState) (u : Unit),
      T.I.checkConstantVal V cv aO aR aS s = .ok (u, s') →
        (V.findV s.store cv.name).isSome = false)
    (hkf : ConLecheX86.Prove.F11.DeclKeepA.KeepsFlagsF2 T) (mode : ConLeche.CheckMode)
    (fe : EnvV) (blk : List CInfoH) (p : BlockShape) :
    ConLecheX86.F2.Prove.F11.Drv.MissIn fe (p.allCtors.map (·.1.name))
      (@ConLecheX86.F2.Prove.F11.Drv.checkBlockQ RState T.I mode fe blk p) := by
  unfold ConLecheX86.F2.Prove.F11.Drv.checkBlockQ
  refine ConLecheX86.F2.Prove.F11.Drv.MissIn.ite (ConLecheX86.F2.Prove.F11.Drv.MissIn.fail T _ _ _) ?_
  refine ConLecheX86.F2.Prove.F11.Drv.MissIn.bind_right (ConLecheX86.Prove.F11.DeclKeepA.dk_pinBoolTrueF2 T)
    fun bt => ?_
  refine ConLecheX86.F2.Prove.F11.Drv.MissIn.bind_right (ConLecheX86.Prove.F11.DeclKeepA.dk_pinBoolFalseF2 T)
    fun bf => ?_
  refine ConLecheX86.F2.Prove.F11.Drv.MissIn.ite (ConLecheX86.F2.Prove.F11.Drv.MissIn.fail T _ _ _) ?_
  refine ConLecheX86.F2.Prove.F11.Drv.MissIn.bind_right_post
    (ConLecheX86.Prove.F11.Drv.DeclKeepRM.dk_reduceMembersF2 T hkf mode fe p.nP p.members)
    (@ConLecheX86.F2.Prove.F11.Drv.CheckBlock.reduceMembers_post RState T.I mode fe p.nP p.members)
    fun ms hrel => ?_
  refine ConLecheX86.F2.Prove.F11.Drv.MissIn.bind_right (ConLecheX86.Prove.F11.DeclKeepA.DK.pure _) fun _ => ?_
  refine ConLecheX86.F2.Prove.F11.Drv.MissIn.bind_right (ConLecheX86.Prove.F11.Drv.DeclKeep.dk_blockIsRecF2 T p)
    fun isRec => ?_
  refine ConLecheX86.F2.Prove.F11.Drv.MissIn.bind_left ?_
  have h := missIn_checkBlockPass_ctors T hccv hkf mode fe { p with members := ms } isRec
  have hc : ({ p with members := ms } : BlockShape).allCtors = p.allCtors := by
    unfold BlockShape.allCtors
    exact congrArg List.flatten (ConLecheX86.Prove.F11.Drv.FreshCtors33.rmrel_ctors hrel)
  rw [hc] at h
  exact h

end ConLecheX86.F2.Prove.F11.Drv.FreshCtors33
