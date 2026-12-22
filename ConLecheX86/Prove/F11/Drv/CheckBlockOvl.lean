import ConLecheX86.M4b.BlockTail
import ConLecheX86.M4b.Ovl

namespace ConLecheX86.Model

open ConLecheX86.Model

/-! ## The list fact -/

/-- Popping a view whose overlay is the original with TWO blocks consed in front, down to the original
length, gives the original view back. The two blocks are the pass's pushes (`o1`) and the tail's (`o2`). -/
theorem EnvV.popOvlTo_append2 (fe : EnvV) (o1 o2 : List CInfoH) :
    ({ fe with ovl := o2 ++ o1 ++ fe.ovl } : EnvV).popOvlTo fe.ovl.length = fe := by
  simp only [EnvV.popOvlTo, List.length_append]
  congr 1
  rw [show o2.length + o1.length + fe.ovl.length - fe.ovl.length = (o2 ++ o1).length by
    rw [List.length_append]; omega]
  exact List.drop_left' (by rfl)

/-- Two extensions compose into one. -/
theorem EnvV.ovl_grows_trans {fe V W : EnvV} {o1 o2 : List CInfoH}
    (h1 : V = { fe with ovl := o1 ++ fe.ovl }) (h2 : W = { V with ovl := o2 ++ V.ovl }) :
    W = { fe with ovl := (o2 ++ o1) ++ fe.ovl } := by
  subst h1; subst h2; simp [List.append_assoc]

namespace Ind

open ConLecheX86.Model ConLeche

variable {σ : Type} [IndCtx σ]

/-! ## The formers' stage: `consBlockInds` conses one entry per member -/

/-- `consBlockInds` only conses onto the overlay. -/
theorem consBlockInds_ovl (p₁ : BlockShape) (isRec : Bool) :
    ∀ (cs : List CValH) (i : Nat) (fe fe₁ : EnvV) (s s' : σ),
      consBlockInds (σ := σ) p₁ isRec cs i fe s = .ok (fe₁, s') →
      ∃ o, fe₁ = { fe with ovl := o ++ fe.ovl } := by
  intro cs
  induction cs with
  | nil =>
    intro i fe fe₁ s s' h
    refine ⟨[], ?_⟩
    simp only [consBlockInds, pure, StateT.pure, Except.pure] at h
    cases h
    simp
  | cons cv rest ih =>
    intro i fe fe₁ s s' h
    rw [consBlockInds] at h
    simp only [bind, StateT.bind, Except.bind] at h
    cases hc : blockCapsAt (σ := σ) p₁ i isRec s with
    | error e => rw [hc] at h; simp at h
    | ok r =>
      obtain ⟨caps, s1⟩ := r
      rw [hc] at h
      have h' : consBlockInds (σ := σ) p₁ isRec rest (i + 1) (fe.push (.indInfo cv caps))
          (IndCtx.bumpGen s1) = .ok (fe₁, s') := by
        first
          | exact h
          | simpa [bumpLGen, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet] using h
      obtain ⟨o, ho⟩ := ih (i + 1) (fe.push (.indInfo cv caps)) fe₁ (IndCtx.bumpGen s1) s' h'
      exact ⟨o ++ [.indInfo cv caps], by
        rw [ho]; simp [EnvV.push, EnvV.pushOvl, List.append_assoc]⟩

/-! ## The pass: `env1` is the formers' view -/

/-! ## The tail: the pure pushers, and the recursor stage giving the view back -/

/-- `consSumCtors` only conses. -/
theorem consSumCtors_ovl (nP : Nat) (Tn : Handle) :
    ∀ (cs : List (CValH × Nat)) (fe : EnvV),
      ∃ o, consSumCtors nP Tn cs fe = { fe with ovl := o ++ fe.ovl } := by
  intro cs
  induction cs with
  | nil => intro fe; exact ⟨[], by first | rfl | simp⟩
  | cons c cs ih =>
    intro fe
    obtain ⟨o, ho⟩ := ih (fe.push (.ctorInfo c.1 nP c.2 Tn))
    refine ⟨o ++ [.ctorInfo c.1 nP c.2 Tn], ?_⟩
    rw [consSumCtors, ho]
    simp [EnvV.push, EnvV.pushOvl, List.append_assoc]

/-- `consBlockCtors` only conses. -/
theorem consBlockCtors_ovl (nP : Nat) :
    ∀ (gs : List (Handle × List (CValH × Nat))) (fe : EnvV),
      ∃ o, consBlockCtors nP gs fe = { fe with ovl := o ++ fe.ovl } := by
  intro gs
  induction gs with
  | nil => intro fe; exact ⟨[], by first | rfl | simp⟩
  | cons g gs ih =>
    intro fe
    obtain ⟨o1, h1⟩ := consSumCtors_ovl nP g.1 g.2 fe
    obtain ⟨o2, h2⟩ := ih (consSumCtors nP g.1 g.2 fe)
    refine ⟨o2 ++ o1, ?_⟩
    rw [show consBlockCtors nP (g :: gs) fe
        = consBlockCtors nP gs (consSumCtors nP g.1 g.2 fe) from rfl, h2, h1]
    simp [List.append_assoc]

/-- `consBlockRecsBareTemp` pushes one entry per element and records one `prev` per push. -/
theorem consBlockRecsBareTemp_ovl (p : BlockShape) :
    ∀ (out : List (CValH × TargetMajor × List Handle)) (m : Nat) (fe : EnvV)
      (prevs : List (Handle × Option CInfoH)),
      ∃ o, (consBlockRecsBareTemp p m out fe prevs).1 = { fe with ovl := o ++ fe.ovl } ∧
        o.length = out.length ∧
        (consBlockRecsBareTemp p m out fe prevs).2.length = prevs.length + out.length := by
  intro out
  induction out with
  | nil =>
    intro m fe prevs
    exact ⟨[], by first | rfl | simp, by first | rfl | simp, by first | rfl | simp⟩
  | cons c out ih =>
    intro m fe prevs
    obtain ⟨cv, tm, hs⟩ := c
    obtain ⟨o, ho, hlen, hp⟩ :=
      ih (m + 1) (fe.push (.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m) false []))
        (prevs ++ [(cv.name, none)])
    refine ⟨o ++ [.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m) false []], ?_, ?_, ?_⟩
    · rw [consBlockRecsBareTemp, ho]
      simp [EnvV.push, EnvV.pushOvl, List.append_assoc]
    · simp [hlen]
    · rw [consBlockRecsBareTemp, hp]; simp; omega

/-- The tail's temporary pushes, popped back off, land exactly on the view they started from. -/
theorem consBlockRecsBareTemp_pop (p : BlockShape)
    (out : List (CValH × TargetMajor × List Handle)) (fe : EnvV) :
    ((consBlockRecsBareTemp p 0 out fe []).2.foldr (fun (n, prev) acc => acc.popTemp n prev)
      (consBlockRecsBareTemp p 0 out fe []).1) = fe := by
  obtain ⟨o, ho, hlen, hp⟩ := consBlockRecsBareTemp_ovl p out 0 fe []
  rw [EnvV.foldr_popTemp, ho, hp]
  simp only [List.length_nil, Nat.zero_add, ← hlen]
  rw [List.drop_left' (by rfl)]

/-- The same with the projection form of the fold that `dsimp` leaves in a goal. -/
theorem consBlockRecsBareTemp_pop' (p : BlockShape)
    (out : List (CValH × TargetMajor × List Handle)) (fe : EnvV) :
    List.foldr (fun x acc => EnvV.popTemp acc x.fst x.snd)
      (consBlockRecsBareTemp p 0 out fe []).fst (consBlockRecsBareTemp p 0 out fe []).snd = fe :=
  consBlockRecsBareTemp_pop p out fe

/-! ## The recursor stage gives the view back -/

/-! ## (T) The tail only conses onto the overlay -/

end Ind
