-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.M4b.BlockTail
import ConLecheX86.M4b.Ovl
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockOvl
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf
namespace ConLecheX86.F2.Model.Ind
open_if_ns ConLecheX86.Model ConLecheX86.Model.Ind

open ConLeche hiding BlockShape classFeR CheckError NestCtorNf ClassRead TargetMajor
open_if_ns ConLecheX86.F2.Model

variable {σ : Type} [IndCtx σ]

/-! ## The pure half: the rule-less recursors pushed and popped (`classFeR`) -/

/-- `classFeR.go` pushes one entry per generated recursor and records one `prev` per push. -/
theorem t168_classFeR_go_ovl (p : BlockShape) :
    ∀ (l : List (CValH × Nat)) (m : Nat) (fe : EnvV) (prevs : List (Handle × Option CInfoH)),
      ∃ o, (classFeR.go p m l fe prevs).1 = { fe with ovl := o ++ fe.ovl } ∧
        o.length = l.length ∧
        (classFeR.go p m l fe prevs).2.length = prevs.length + l.length := by
  intro l
  induction l with
  | nil =>
    intro m fe prevs
    exact ⟨[], by first | rfl | simp, by first | rfl | simp, by first | rfl | simp⟩
  | cons c l ih =>
    intro m fe prevs
    obtain ⟨cvF2, k⟩ := c
    obtain ⟨o, ho, hlen, hp⟩ :=
      ih (m + 1) (fe.push (.recInfo cvF2 (p.majorIdxAt m) (p.rulePrefixAt m) false []))
        (prevs ++ [(cvF2.name, none)])
    refine ⟨o ++ [.recInfo cvF2 (p.majorIdxAt m) (p.rulePrefixAt m) false []], ?_, ?_, ?_⟩
    · rw [classFeR.go, ho]
      simp [EnvV.push, EnvV.pushOvl, List.append_assoc]
    · simp [hlen]
    · rw [classFeR.go, hp]; simp; omega

/-- **The temporary recursors, popped, land exactly on the view they were pushed onto.** -/
theorem t168_classFeR_pop (p : BlockShape) (cvGs : List CValH) (recCls : List Nat) (fe : EnvV) :
    ((classFeR p cvGs recCls fe).2.foldr (fun (n, prev) acc => acc.popTemp n prev)
      (classFeR p cvGs recCls fe).1) = fe := by
  obtain ⟨o, ho, hlen, hp⟩ := t168_classFeR_go_ovl p (cvGs.zip recCls) 0 fe []
  rw [classFeR, EnvV.foldr_popTemp, ho, hp]
  simp only [List.length_nil, Nat.zero_add, ← hlen]
  rw [List.drop_left' (by rfl)]

/-- The same in the projection form `dsimp` leaves behind (defeq by structure eta). -/
theorem t168_classFeR_pop' (p : BlockShape) (cvGs : List CValH) (recCls : List Nat) (fe : EnvV) :
    (List.foldr (fun x acc => EnvV.popTemp acc x.1 x.2) (classFeR p cvGs recCls fe).1
      (classFeR p cvGs recCls fe).2) = fe :=
  t168_classFeR_pop p cvGs recCls fe

/-- `EnvV.setFlags` is the identity on this model's view. -/
theorem t168_setFlags_self (fe : EnvV) (a b : Bool) : fe.setFlags a b = fe := rfl

omit [IndCtx σ] in
private theorem t168_bind_ok {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s' : σ} {b : β}
    (h : (x >>= f) s = .ok (b, s')) : ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (b, s') := by
  simp only [bind, StateT.bind] at h
  cases hx : x s with
  | error e => rw [hx] at h; cases h
  | ok q => rw [hx] at h; exact ⟨q.1, q.2, rfl, h⟩

omit [IndCtx σ] in
private theorem t168_fail_ok {α : Type} {e : CheckError} {s s' : σ} {a : α}
    (h : (fail e : AM σ α) s = .ok (a, s')) : False := by
  have hf : (fail e : AM σ α) s = .error e.exit := rfl
  rw [hf] at h
  exact nomatch h

omit [IndCtx σ] in
private theorem t168_ite_ok {α : Type} {c : Prop} [Decidable c] {X Y : AM σ α} {s s' : σ} {a : α}
    (h : (if c then X else Y) s = .ok (a, s')) :
    (c ∧ X s = .ok (a, s')) ∨ (¬ c ∧ Y s = .ok (a, s')) := by
  by_cases hc : c
  · rw [if_pos hc] at h; exact Or.inl ⟨hc, h⟩
  · rw [if_neg hc] at h; exact Or.inr ⟨hc, h⟩

omit [IndCtx σ] in
private theorem t168_pure_ok {α : Type} {a b : α} {s s' : σ} (h : (pure a : AM σ α) s = .ok (b, s')) :
    b = a ∧ s' = s := by
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

local macro "peel " hh:ident : tactic =>
  `(tactic| repeat' (first
      | exact absurd $hh t168_fail_ok
      | (replace $hh:ident := t168_bind_ok $hh
         obtain ⟨_, _, hl, $hh:ident⟩ := $hh
         first
           | exact absurd hl t168_fail_ok
           | (clear hl; try dsimp only at $hh:ident))))

local macro "guard " hh:ident : tactic =>
  `(tactic| (replace $hh:ident := t168_ite_ok $hh
             rcases $hh:ident with ⟨-, $hh:ident⟩ | ⟨-, $hh:ident⟩))

local macro "body " hh:ident : tactic =>
  `(tactic|
    (peel $hh
     guard $hh
     · peel $hh
       split at $hh:ident
       · peel $hh
       · peel $hh
         obtain ⟨he, -⟩ := t168_pure_ok $hh
         rw [(Prod.mk.inj he).1, t168_setFlags_self]
         exact t168_classFeR_pop' _ _ _ _
     · peel $hh))

theorem t168_genRecCheck_view (mode : CheckMode) (fe fe2 : EnvV) (p : BlockShape) (nestedBit : Bool)
    (params : List Handle) (tbl : List NestCtorNf) (rd : ClassRead) (ms : List TargetMajor)
    (block : List CInfoH) (out : List (CValH × TargetMajor × List Handle)) (s s' : σ)
    (h : genRecCheckF2 mode fe p nestedBit params tbl rd ms block s = .ok ((fe2, out), s')) :
    fe2 = fe := by
  unfold genRecCheckF2 at h
  try dsimp only at h
  peel h
  guard h
  · peel h
  · peel h
    guard h
    · peel h
      guard h
      · body h
      · peel h
    · body h

theorem t168_genRecRestores : GenRecRestores σ :=
  fun mode fe fe2 p nestedBit params tbl rd ms block out s s' h =>
    t168_genRecCheck_view mode fe fe2 p nestedBit params tbl rd ms block out s s' h

/-- **(T), with no hypothesis left: the tail of `ib_check_block` only conses onto the overlay.** A
successful `checkBlockTail` answers with the pass's view `q.env1` and a block of constants consed in
front of its overlay; the base and the well-known handles are the pass's. -/
theorem t168_tail_ovl_grows (mode : CheckMode) (block : List CInfoH) (q : BlockPass)
    (Q : List ProjTableH) (fe5 : EnvV) (s s' : σ)
    (h : checkBlockTailF2 mode block q Q s = .ok (fe5, s')) :
    ∃ o, fe5 = { q.env1 with ovl := o ++ q.env1.ovl } :=
  tail_ovl_grows t168_genRecRestores mode block q Q fe5 s s' h

end ConLecheX86.F2.Model.Ind
