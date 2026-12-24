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

end ConLecheX86.Prove.F11.Drv.FreshCtors33
