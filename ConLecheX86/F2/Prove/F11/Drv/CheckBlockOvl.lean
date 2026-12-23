-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.Prove.F11.Drv.CheckBlockOvl
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2

namespace ConLecheX86.F2.Model.Ind

open ConLecheX86.Model ConLecheX86.Model.Ind

variable {σ : Type} [IndCtx σ]

/-- **Stage 1 only conses**: a successful run returns a view whose overlay is the caller's
with a block consed in front, and whose other fields are the caller's. -/
theorem checkBlockInds_ovl (mode : ConLeche.CheckMode) (fe fe₁ : EnvV) (p p₁ : BlockShape) (isRec : Bool)
    (s s' : σ) (h : checkBlockIndsF2 mode fe p isRec s = .ok ((fe₁, p₁), s')) :
    ∃ o, fe₁ = { fe with ovl := o ++ fe.ovl } := by
  cases hp : p.members with
  | nil =>
    rw [checkBlockIndsF2, hp] at h
    simp [fail, throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map, Except.map] at h
  | cons ms₀ rest =>
    rw [checkBlockIndsF2, hp] at h
    simp only [bind, StateT.bind, Except.bind] at h
    split at h
    · simp at h
    · rename_i r hr
      obtain ⟨⟨cvTa₀, s₀⟩, s1⟩ := r
      split at h
      · simp at h
      · rename_i r2 hr2
        obtain ⟨cvs, s2⟩ := r2
        split at h
        · simp at h
        · rename_i r3 hr3
          obtain ⟨_, s3⟩ := r3
          split at h
          · simp at h
          · rename_i r4 hr4
            obtain ⟨pp, s4⟩ := r4
            split at h
            · simp at h
            · rename_i r5 hr5
              obtain ⟨feB, s5⟩ := r5
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨⟨rfl, -⟩, -⟩ := h
              exact consBlockInds_ovl (σ := σ) pp isRec _ 0 fe feB s4 s5 hr5

/-- **(P) The pass only conses onto the overlay**. -/
theorem pass_ovl_grows (mode : ConLeche.CheckMode) (fe : EnvV) (p₀ : BlockShape) (isRec : Bool)
    (q : BlockPass) (s s' : σ) (h : checkBlockPassOnceF2 mode fe p₀ isRec s = .ok (q, s')) :
    ∃ o, q.env1 = { fe with ovl := o ++ fe.ovl } := by
  rw [checkBlockPassOnceF2] at h
  simp only [bind, StateT.bind, Except.bind] at h
  split at h
  · simp at h
  · rename_i r hr
    obtain ⟨⟨fe₁, p₁⟩, s1⟩ := r
    obtain ⟨o, ho⟩ := checkBlockInds_ovl (σ := σ) mode fe fe₁ p₀ p₁ isRec s s1 hr
    refine ⟨o, ?_⟩
    rw [← ho]
    clear ho hr
    repeat' (first
      | (simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; done)
      | (split at h; rotate_left)
      | simp at h)
    all_goals first
      | (exfalso; simp at h)
      | (simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
         obtain ⟨rfl, -⟩ := h
         rfl)

private theorem bind_ok_inv' {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s' : σ} {r : β}
    (h : (x >>= f) s = .ok (r, s')) : ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (r, s') := by
  have e : (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl
  rw [e] at h
  revert h
  cases hx : x s with
  | error e => intro h; exact nomatch h
  | ok p => obtain ⟨a, s₁⟩ := p; intro h; exact ⟨a, s₁, rfl, h⟩

abbrev GenRecRestores (σ : Type) [IndCtx σ] : Prop :=
  ∀ (mode : ConLeche.CheckMode) (fe fe2 : EnvV) (p : BlockShape) (nestedBit : Bool) (params : List Handle)
    (tbl : List NestCtorNf) (rd : ClassRead) (ms : List TargetMajor) (block : List CInfoH)
    (out : List (CValH × TargetMajor × List Handle)) (s s' : σ),
    genRecCheckF2 mode fe p nestedBit params tbl rd ms block s = .ok ((fe2, out), s') → fe2 = fe

/-- **(T) The tail only conses onto the overlay**. -/
theorem tail_ovl_grows (hgrv : GenRecRestores σ)
    (mode : ConLeche.CheckMode) (block : List CInfoH) (q : BlockPass) (Q : List ProjTableH)
    (fe5 : EnvV) (s s' : σ) (h : checkBlockTailF2 mode block q Q s = .ok (fe5, s')) :
    ∃ o, fe5 = { q.env1 with ovl := o ++ q.env1.ovl } := by
  unfold checkBlockTailF2 at h
  obtain ⟨-, s1, -, h⟩ := bind_ok_inv' h
  try dsimp only at h
  obtain ⟨-, s2, -, h⟩ := bind_ok_inv' h
  try dsimp only at h
  obtain ⟨-, s3, -, h⟩ := bind_ok_inv' h
  try dsimp only at h
  obtain ⟨-, s4, -, h⟩ := bind_ok_inv' h
  try dsimp only at h
  obtain ⟨-, s5, -, h⟩ := bind_ok_inv' h
  try dsimp only at h
  obtain ⟨⟨fe2b, out2⟩, s6, hrec, h⟩ := bind_ok_inv' h
  try dsimp only at h
  obtain ⟨-, s7, -, h⟩ := bind_ok_inv' h
  try dsimp only at h
  obtain ⟨-, s8, -, h⟩ := bind_ok_inv' h
  try dsimp only at h
  obtain ⟨-, s9, -, h⟩ := bind_ok_inv' h
  try dsimp only at h
  obtain ⟨-, s10, -, h⟩ := bind_ok_inv' h
  try dsimp only at h
  obtain ⟨-, s11, -, h⟩ := bind_ok_inv' h
  try dsimp only at h
  obtain ⟨-, s12, -, h⟩ := bind_ok_inv' h
  try dsimp only at h
  obtain ⟨-, s13, -, h⟩ := bind_ok_inv' h
  try dsimp only at h
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  obtain ⟨o, ho⟩ := consBlockCtors_ovl q.p.nP q.p.ctorGroups q.env1
  refine ⟨o, ?_⟩
  rw [checkBlockRecF2] at hrec
  have hb := hgrv mode _ fe2b q.p (blockNestedBit q.p q.kinds) q.params q.tbl q.rd q.cls block out2
    s5 s6 hrec
  rw [EnvV.setFlags, consBlockRecsBareTemp_pop', hb, ho]

end ConLecheX86.F2.Model.Ind
