-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.M4b.BlockShape
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.Blk.ReadBlockLps
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk

variable {σ : Type}

theorem bind_ok {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s' : σ} {b : β}
    (h : (x >>= f) s = .ok (b, s')) : ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (b, s') := by
  have e : (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl
  rw [e] at h
  revert h
  cases hx : x s with
  | error e => intro h; exact nomatch h
  | ok p => obtain ⟨a, s₁⟩ := p; intro h; exact ⟨a, s₁, rfl, h⟩

theorem pure_ok {α : Type} {a b : α} {s s' : σ} (h : (Pure.pure a : AM σ α) s = .ok (b, s')) :
    b = a ∧ s' = s := by
  simp only [Pure.pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- No `.ok` answer from a `pure (.error e)`. -/
theorem pure_err_ne {α : Type} {e : CheckError} {p : α} {s s' : σ}
    (h : (Pure.pure (.error e) : AM σ (Except CheckError α)) s = .ok (.ok p, s')) : False := by
  have := (pure_ok h).1
  cases this

/-- **The members the reader builds** declare the first former's level parameters, whatever the counts and groups:
the first member's list (what `BlockShape.lps` reads) is that list. -/
theorem members_lps (cvT0 : CValH) (cvTs' : List CValH) (ns : List Nat) (groups : List (List (CValH × Nat)))
    (htl : (cvT0 :: cvTs').all (fun c => c.levelParams == cvT0.levelParams) = true) :
    ∀ ms ∈ ((((cvT0 :: cvTs').zip ns).zip groups).map fun a => (⟨a.1.1, a.1.1, a.1.2, a.2⟩ : MemberShape)),
      ms.cvT.levelParams =
        (match ((((cvT0 :: cvTs').zip ns).zip groups).map fun a => (⟨a.1.1, a.1.1, a.1.2, a.2⟩ : MemberShape))
          with
          | [] => []
          | m :: _ => m.cvT.levelParams) := by
  intro ms hms
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hms
  have h1 : a.1.1 ∈ cvT0 :: cvTs' := (List.of_mem_zip (List.of_mem_zip ha).1).1
  have h2 := List.all_eq_true.1 htl a.1.1 h1
  have h3 : a.1.1.levelParams = cvT0.levelParams := beq_iff_eq.1 h2
  rcases ns with _ | ⟨n0, ns'⟩
  · simp at ha
  rcases groups with _ | ⟨g0, gs'⟩
  · simp at ha
  simp only [List.zip_cons_cons, List.map_cons]
  exact h3

variable [IndCtx σ]

/-- **`readBlockShape`'s answer**: every member declares the block's level parameters. -/
theorem readBlockShape_lps {nPd : Nat} {block : List CInfoH} {s s' : σ} {p : BlockShape}
    (h : readBlockShapeMkF2 nPd block s = .ok (.ok p, s')) : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps := by
  unfold readBlockShapeMkF2 at h
  rcases hb : blockSplit block with _ | ⟨cvTs, cs, rs⟩
  · rw [hb] at h; exact (pure_err_ne h).elim
  rw [hb] at h
  rcases cvTs with _ | ⟨cvT0, cvTs'⟩
  · exact (pure_err_ne h).elim
  rcases rs with _ | ⟨⟨cvR0, r1, r2, r3, r4⟩, rs'⟩
  · exact (pure_err_ne h).elim
  dsimp only at h
  obtain ⟨r, s1, -, h⟩ := bind_ok h
  rcases r with e | ns
  · exact (pure_err_ne h).elim
  dsimp only at h
  cases htl : (cvT0 :: cvTs').all (fun c => c.levelParams == cvT0.levelParams)
  · simp only [htl, Bool.not_false, ite_true] at h
    exact (pure_err_ne h).elim
  simp only [htl, Bool.not_true, Bool.false_eq_true, ite_false] at h
  cases hcp : cs.all (fun c => c.2.1 == nPd)
  · simp only [hcp, Bool.not_false, ite_true] at h
    exact (pure_err_ne h).elim
  simp only [hcp, Bool.not_true, Bool.false_eq_true, ite_false] at h
  cases hcl : cs.all (fun c => c.1.levelParams == cvT0.levelParams)
  · simp only [hcl, Bool.not_false, ite_true] at h
    split at h <;> exact (pure_err_ne h).elim
  simp only [hcl, Bool.not_true, Bool.false_eq_true, ite_false] at h
  have key : ∀ (groups : List (List (CValH × Nat))) (recsL : List RecShape) (o : Option Handle) {sv' : Handle}
      {ip : Bool} {st : σ},
      (match o with
        | some elim => pure (.ok ⟨((((cvT0 :: cvTs').zip ns).zip groups).map fun a => ⟨a.1.1, a.1.1, a.1.2, a.2⟩),
            recsL, nPd, elim, sv', true, ip, none⟩)
        | none => do
          let anon ← internNNodeF2 .anonymous
          pure (.ok ⟨((((cvT0 :: cvTs').zip ns).zip groups).map fun a => ⟨a.1.1, a.1.1, a.1.2, a.2⟩),
            recsL, nPd, anon, sv', false, ip, none⟩) : AM σ (Except CheckError BlockShape)) st = .ok (.ok p, s') →
      ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps := by
    intro groups recsL o sv' ip st ho
    rcases o with _ | elim
    · obtain ⟨anon, s8, -, ho⟩ := bind_ok ho
      obtain ⟨hp, -⟩ := pure_ok ho
      cases hp
      exact members_lps cvT0 cvTs' ns groups htl
    · obtain ⟨hp, -⟩ := pure_ok ho
      cases hp
      exact members_lps cvT0 cvTs' ns groups htl
  obtain ⟨sv, s2, -, h⟩ := bind_ok h
  rcases sv with _ | q
  · dsimp only at h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    exact key _ _ _ h
  · dsimp only at h
    obtain ⟨d, s3, -, h⟩ := bind_ok h
    cases d <;> (try dsimp only at h) <;>
    · obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      exact key _ _ _ h

/-- **`readBlock_lps`**: a block that `readBlock` reads has every member declaring the block's level parameters
(`ms.cvT.levelParams = p.lps`), the fact `InA.regs`' conjunct (2) asks of `ib_install`'s caller. -/
theorem readBlock_lps {nPd : Nat} {block : List CInfoH} {s s' : σ} {p : BlockShape}
    (h : readBlockF2 nPd block s = .ok (.ok p, s')) : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps := by
  unfold readBlockF2 at h
  obtain ⟨r, s1, h1, h⟩ := bind_ok h
  rcases r with e | p0
  · exact (pure_err_ne h).elim
  obtain ⟨hp, -⟩ := pure_ok h
  cases hp
  have := readBlockShape_lps h1
  exact fun ms hms => this ms hms

end ConLecheX86.F2.Prove.F11.Blk.ReadBlockLps
