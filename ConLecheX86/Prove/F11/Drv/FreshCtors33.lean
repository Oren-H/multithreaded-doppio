import ConLecheX86.Prove.F11.Drv.IndGlueFresh202
import ConLecheX86.Prove.F11.Drv.BlockDeclKeepShared
import ConLecheX86.Prove.F11.Drv.DkInds
import ConLecheX86.Prove.F11.Drv.ReduceMembersDeclKeep

open Kraken.X64

set_option autoImplicit false

namespace ConLecheX86.Prove.F11.Drv.FreshCtors33

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv

/-! ## Two posts -/

section Posts

variable {σ : Type} [IndCtx σ]

/-- `withSort` keeps the members. -/
theorem withSort_members (p : BlockShape) (s : Handle) :
    CheckBlock.cbPost (p.withSort s : AM σ BlockShape) (fun p₁ => p₁.members = p.members) := by
  unfold BlockShape.withSort
  refine CheckBlock.cbPost_bind (CheckBlock.cbPost_any _) fun z _ => ?_
  refine CheckBlock.cbPost_bind (CheckBlock.cbPost_any _) fun eq _ => ?_
  exact CheckBlock.cbPost_pure rfl

/-- `checkBlockInds`' answer: the grown view over `fe` (as `CheckBlock.checkBlockInds_post`) and the same
members. -/
theorem checkBlockInds_post_members (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape)
    (isRec : Bool) :
    CheckBlock.cbPost (checkBlockInds mode fe p isRec : AM σ _)
      (fun r => CheckBlock.OvlX fe r.1 ∧ r.2.members = p.members) := by
  unfold checkBlockInds
  split
  · exact CheckBlock.cbPost_fail _ _
  · dsimp only
    refine CheckBlock.cbPost_bind (CheckBlock.cbPost_any _) ?_
    rintro ⟨cvTa₀, s₀⟩ -
    dsimp only
    refine CheckBlock.cbPost_bind (CheckBlock.cbPost_any _) fun cvs _ => ?_
    refine CheckBlock.cbPost_bind (CheckBlock.cbPost_any _) fun _ _ => ?_
    refine CheckBlock.cbPost_bind (withSort_members p s₀) fun p₁ hp₁ => ?_
    refine CheckBlock.cbPost_bind (CheckBlock.consBlockInds_post _ _ _ _ _) fun fe₁ h => ?_
    exact CheckBlock.cbPost_pure ⟨h, hp₁⟩

end Posts

/-! ## Names -/

/-- `BlockShape.allCtors` reads only the members. -/
theorem allCtors_of_members {p q : BlockShape} (h : q.members = p.members) : q.allCtors = p.allCtors := by
  unfold BlockShape.allCtors
  rw [h]

/-- The reduced members carry the same constructors (`RMRel` changes only each `cvT`'s type). -/
theorem rmrel_ctors : ∀ {ms v : List MemberShape}, CheckBlock.RMRel ms v →
    v.map (·.ctors) = ms.map (·.ctors)
  | _, _, h => by
    induction h with
    | nil => rfl
    | @cons a b as bs hab _ ih =>
      obtain ⟨ty, rfl⟩ := hab
      simpa using ih

/-! ## The miss, from the leaf up -/

variable [X86WP.XHost]

/-- A miss at a grown view is a miss at the view it grew from (`findV_of_ovlX`, run-wise). -/
theorem MissIn.descend {α : Type} {V V' : EnvV} {ns : List Handle} {x : AM RState α}
    (h : CheckBlock.OvlX V V') (hm : MissIn V' ns x) : MissIn V ns x :=
  fun s a s' hr n hn => findV_of_ovlX h (hm s a s' hr n hn)

/-- One constructor: its check is `checkSumCtor`'s first instruction, at the view the stage is given. -/
theorem missIn_checkSumCtor (T : TierI)
    (hccv : ∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (s s' : RState) (u : Unit),
      T.I.checkConstantVal V cv aO aR aS s = .ok (u, s') →
        (V.findV s.store cv.name).isSome = false)
    (mode : ConLeche.CheckMode) (fe₀ fe : EnvV) (Ty : Handle) (lps : List Handle) (nP nIdx : Nat)
    (resSort : Handle) (isProp large : Bool) (cvC : CValH) (nF : Nat) (cvTa : CValH) :
    MissIn fe [cvC.name]
      (@checkSumCtor RState T.I mode fe₀ fe Ty lps nP nIdx resSort isProp large cvC nF cvTa) := by
  unfold checkSumCtor
  exact MissIn.bind_left (MissIn.ccv T hccv mode fe cvC false false false)

theorem missIn_checkSumCtors (T : TierI)
    (hccv : ∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (s s' : RState) (u : Unit),
      T.I.checkConstantVal V cv aO aR aS s = .ok (u, s') →
        (V.findV s.store cv.name).isSome = false)
    (hkf : ConLecheX86.Prove.F11.DeclKeepA.KeepsFlags T) (mode : ConLeche.CheckMode)
    (fe₀ fe : EnvV) (Ty : Handle) (lps : List Handle) (nP nIdx : Nat)
    (resSort : Handle) (isProp large : Bool) (cvTa : CValH) :
    ∀ cs : List (CValH × Nat),
      MissIn fe (cs.map (·.1.name))
        (@checkSumCtors RState T.I mode fe₀ fe Ty lps nP nIdx resSort isProp large cvTa cs)
  | [] => MissIn.nil _ _
  | c :: cs => by
    unfold checkSumCtors
    exact MissIn.append
      (MissIn.bind_left (missIn_checkSumCtor T hccv mode fe₀ fe Ty lps nP nIdx resSort isProp large c.1 c.2 cvTa))
      (MissIn.bind_right
        (ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_checkSumCtor T hkf mode fe₀ fe Ty lps nP nIdx resSort
          isProp large c.1 c.2 cvTa)
        fun _ => missIn_checkSumCtors T hccv hkf mode fe₀ fe Ty lps nP nIdx resSort isProp large cvTa cs)

/-- Every member's constructors, in block order. -/
theorem missIn_checkBlockCtors (T : TierI)
    (hccv : ∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (s s' : RState) (u : Unit),
      T.I.checkConstantVal V cv aO aR aS s = .ok (u, s') →
        (V.findV s.store cv.name).isSome = false)
    (hkf : ConLecheX86.Prove.F11.DeclKeepA.KeepsFlags T) (mode : ConLeche.CheckMode)
    (fe₀ fe : EnvV) (p : BlockShape) :
    ∀ L : List MemberShape,
      MissIn fe ((L.map (·.ctors)).flatten.map (·.1.name)) (@checkBlockCtors RState T.I mode fe₀ fe p L)
  | [] => MissIn.nil _ _
  | ms :: rest => by
    unfold checkBlockCtors
    rw [List.map_cons, List.flatten_cons, List.map_append]
    exact MissIn.append
      (MissIn.bind_left (missIn_checkSumCtors T hccv hkf mode fe₀ fe ms.cvT.name p.lps p.nP ms.nIdx
        p.resSort p.isProp p.large ms.cvT ms.ctors))
      (MissIn.bind_right
        (ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_checkSumCtors T hkf mode fe₀ fe ms.cvT.name p.lps p.nP
          ms.nIdx p.resSort p.isProp p.large ms.cvT ms.ctors)
        fun _ => missIn_checkBlockCtors T hccv hkf mode fe₀ fe p rest)

/-- **The pass, for the constructors**: `checkBlockInds` runs first and keeps the declaration words; its answer
`(fe₁, p₁)` grows `fe` and keeps the members; `flushCaches` is a `pure`; the constructors' stage misses every
constructor at `fe₁`, which descends to `fe`. -/
theorem missIn_checkBlockPass_ctors (T : TierI)
    (hccv : ∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (s s' : RState) (u : Unit),
      T.I.checkConstantVal V cv aO aR aS s = .ok (u, s') →
        (V.findV s.store cv.name).isSome = false)
    (hkf : ConLecheX86.Prove.F11.DeclKeepA.KeepsFlags T) (mode : ConLeche.CheckMode)
    (fe : EnvV) (p : BlockShape) (isRec : Bool) :
    MissIn fe (p.allCtors.map (·.1.name)) (@checkBlockPass RState T.I mode fe p isRec) := by
  unfold checkBlockPass
  refine MissIn.bind_right_post
    (ConLecheX86.Prove.F11.Drv.DkInds.dk_checkBlockInds T hkf mode fe p isRec)
    (@checkBlockInds_post_members RState T.I mode fe p isRec) ?_
  rintro ⟨fe₁, p₁⟩ ⟨hov, hmem⟩
  dsimp only at hov hmem ⊢
  refine MissIn.bind_right (ConLecheX86.Prove.F11.DeclKeepA.DK.pure _) fun _ => ?_
  refine MissIn.bind_left ?_
  rw [← allCtors_of_members hmem]
  exact MissIn.descend hov (missIn_checkBlockCtors T hccv hkf mode fe₁ fe₁ p₁ p₁.members)

/-- **Row 3, `ind:fresh>miss-ctors`**: every accepting run of call 3 misses every constructor's name at `fe`
and at call 3's ENTRY store. The statement of `FreshSkeleton.missIn_ctors` (`hccv` written out: `CcvMisses T`
is an `abbrev` of it). -/
theorem missIn_ctors (T : TierI)
    (hccv : ∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (s s' : RState) (u : Unit),
      T.I.checkConstantVal V cv aO aR aS s = .ok (u, s') →
        (V.findV s.store cv.name).isSome = false)
    (hkf : ConLecheX86.Prove.F11.DeclKeepA.KeepsFlags T) (mode : ConLeche.CheckMode)
    (fe : EnvV) (blk : List CInfoH) (p : BlockShape) :
    MissIn fe (p.allCtors.map (·.1.name)) (@checkBlockQ RState T.I mode fe blk p) := by
  unfold checkBlockQ
  refine MissIn.ite (MissIn.fail T _ _ _) ?_
  refine MissIn.bind_right (ConLecheX86.Prove.F11.DeclKeepA.dk_pinBoolTrue T) fun bt => ?_
  refine MissIn.bind_right (ConLecheX86.Prove.F11.DeclKeepA.dk_pinBoolFalse T) fun bf => ?_
  refine MissIn.ite (MissIn.fail T _ _ _) ?_
  refine MissIn.bind_right_post
    (ConLecheX86.Prove.F11.Drv.DeclKeepRM.dk_reduceMembers T hkf mode fe p.nP p.members)
    (@CheckBlock.reduceMembers_post RState T.I mode fe p.nP p.members) fun ms hrel => ?_
  refine MissIn.bind_right (ConLecheX86.Prove.F11.DeclKeepA.DK.pure _) fun _ => ?_
  refine MissIn.bind_right (ConLecheX86.Prove.F11.Drv.DeclKeep.dk_blockIsRec T p) fun isRec => ?_
  refine MissIn.bind_left ?_
  have h := missIn_checkBlockPass_ctors T hccv hkf mode fe { p with members := ms } isRec
  have hc : ({ p with members := ms } : BlockShape).allCtors = p.allCtors := by
    unfold BlockShape.allCtors
    exact congrArg List.flatten (rmrel_ctors hrel)
  rw [hc] at h
  exact h

end ConLecheX86.Prove.F11.Drv.FreshCtors33
