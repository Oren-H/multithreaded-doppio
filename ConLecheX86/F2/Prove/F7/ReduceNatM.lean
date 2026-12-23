import ConLecheX86.F2.Prove.F7.ReduceNatC
import ConLecheX86.M3b.Runs

open Kraken.X64

open ConLeche ConLeche.Cached
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link

namespace ConLecheX86.F2.Prove.F7.ReduceNat
noncomputable section

variable {k : KnotH} {fe : EnvV}

/-- A view, then the rest. -/
theorem view_bind {α : Type} {h : H} {v : NodeE} {σ : RState} {f : NodeE → RM α} {r : α} {σ' : RState}
    (hv : σ.store.viewE? h = some v) (hf : f v σ = .ok (r, σ')) : (viewE h >>= f) σ = .ok (r, σ') :=
  (ConLecheX86.Link.RM.bind_ok).mpr ⟨v, σ, viewE_ok.mpr ⟨hv, rfl⟩, hf⟩

/-- A view, as an equation of runs. -/
theorem view_bind_eq {α : Type} {h : H} {v : NodeE} {σ : RState} {f : NodeE → RM α}
    (hv : σ.store.viewE? h = some v) : (viewE h >>= f) σ = f v σ := by
  unfold viewE
  rm_simp [hv]

theorem raw_lit {w n : Nat} {σ : RState} (hv : σ.store.viewE? w = some (.natLit n)) :
    rawNatLitH?F2 fe w σ = .ok (some n, σ) := by
  unfold rawNatLitH?F2
  refine view_bind hv ?_
  rm_simp [id]

theorem raw_zero {w c us z : Nat} {σ σ1 : RState} (hv : σ.store.viewE? w = some (.const c us))
    (hl : σ.store.viewLs? us = some []) (hc : wkIs fe c .natZeroName = true)
    (hm : mkNatLitHF2 0 σ = .ok (z, σ1)) : rawNatLitH?F2 fe w σ = .ok (some 0, σ1) := by
  unfold rawNatLitH?F2
  refine view_bind hv ?_
  rm_simp [levelsNilQH, hl, hc, hm]

theorem raw_const_none {w c us : Nat} {σ : RState} (hv : σ.store.viewE? w = some (.const c us))
    (hn : ¬ (σ.store.viewLs? us = some [] ∧ wkIs fe c .natZeroName = true)) :
    rawNatLitH?F2 fe w σ = .ok (none, σ) := by
  unfold rawNatLitH?F2
  refine view_bind hv ?_
  by_cases hl : σ.store.viewLs? us = some []
  · have hc : wkIs fe c .natZeroName = false := by
      cases h : wkIs fe c .natZeroName
      · rfl
      · exact absurd ⟨hl, h⟩ hn
    rm_simp [levelsNilQH, hl, hc]
  · rm_simp [levelsNilQH, hl]

theorem raw_other {w : Nat} {v : NodeE} {σ : RState} (hv : σ.store.viewE? w = some v)
    (hnl : ∀ n, v ≠ .natLit n) (hnc : ∀ c us, v ≠ .const c us) : rawNatLitH?F2 fe w σ = .ok (none, σ) := by
  unfold rawNatLitH?F2
  refine view_bind hv ?_
  cases v with
  | natLit n => exact absurd rfl (hnl n)
  | const c us => exact absurd rfl (hnc c us)
  | _ => rm_simp [id]

/-! ## `reduceNatHMkF2`: the shapes that answer `none` at once -/

theorem rn_notapp {d e : Nat} {v : NodeE} {σ : RState} (hv : σ.store.viewE? e = some v)
    (hn : ∀ f b, v ≠ .app f b) : reduceNatHMkF2 k fe d e σ = .ok (none, σ) := by
  unfold reduceNatHMkF2
  refine view_bind hv ?_
  cases v with
  | app f b => exact absurd rfl (hn f b)
  | _ => rm_simp [id]

theorem rn_head_other {d e f1 b : Nat} {v1 : NodeE} {σ : RState} (hv : σ.store.viewE? e = some (.app f1 b))
    (h1 : σ.store.viewE? f1 = some v1) (hc : ∀ c us, v1 ≠ .const c us) (ha : ∀ f a, v1 ≠ .app f a) :
    reduceNatHMkF2 k fe d e σ = .ok (none, σ) := by
  unfold reduceNatHMkF2
  refine view_bind hv ?_
  refine view_bind h1 ?_
  cases v1 with
  | const c us => exact absurd rfl (hc c us)
  | app f a => exact absurd rfl (ha f a)
  | _ => rm_simp [id]

/-! ## The `succ` arm -/

theorem rn_s_lv {d e f1 b c us : Nat} {σ : RState} (hv : σ.store.viewE? e = some (.app f1 b))
    (h1 : σ.store.viewE? f1 = some (.const c us)) (hl : σ.store.viewLs? us ≠ some []) :
    reduceNatHMkF2 k fe d e σ = .ok (none, σ) := by
  unfold reduceNatHMkF2
  refine view_bind hv ?_
  refine view_bind h1 ?_
  rm_simp [levelsNilQH, hl]

/-- The head is `Nat.succ` and the basis of the `Nat` literals is not stored. -/
theorem rn_s_no {d e f1 b c us : Nat} {σ : RState} (hv : σ.store.viewE? e = some (.app f1 b))
    (h1 : σ.store.viewE? f1 = some (.const c us)) (hl : σ.store.viewLs? us = some [])
    (hs : wkIs fe c .natSuccName = true) (hn : natLitH σ.store fe fe.wk = false) :
    reduceNatHMkF2 k fe d e σ = .ok (none, σ) := by
  unfold reduceNatHMkF2
  refine view_bind hv ?_
  refine view_bind h1 ?_
  rm_simp [levelsNilQH, hl, natLitV, hs, hn]

/-- The head is a constant without levels other than `Nat.succ`: the byte array arms. -/
theorem rn_s_byte {d e f1 b c us : Nat} {σ : RState} (hv : σ.store.viewE? e = some (.app f1 b))
    (h1 : σ.store.viewE? f1 = some (.const c us)) (hl : σ.store.viewLs? us = some [])
    (hs : wkIs fe c .natSuccName = false) :
    reduceNatHMkF2 k fe d e σ = reduceByteHF2 k fe d e σ := by
  unfold reduceNatHMkF2
  rw [view_bind_eq hv]; dsimp only; rw [view_bind_eq h1]; dsimp only
  rm_simp [levelsNilQH, hl, hs]

theorem ite_bind' {α β : Type} {c : Prop} [Decidable c] (x y : RM α) (f : α → RM β) :
    (if c then x else y) >>= f = if c then x >>= f else y >>= f := by split <;> rfl

/-- `succM` is the `succ` arm's tail of `reduceNatHMkF2`. -/
theorem succ_eq (fe : EnvV) (n : Nat) :
    (do
      let maxNatSize ← maxNatSizeH
      if natSizeBytes (n + 1) > maxNatSize then failE natNumeralTooBig
      let r ← mkNatLitHMkF2 (n + 1)
      pure (some r) : RM (Option H)) = (do let r ← succM ⟨0, n⟩ fe false; pure (some r)) := by
  unfold succM
  simp only [bind_assoc, ite_bind']

/-- `binM` is the binary arm's tail of `reduceNatHMkF2`. -/
theorem bin_eq (fe : EnvV) (op : NatBinOp) (n₁ n₂ : Nat) :
    (do
      let maxNatSize ← maxNatSizeH
      match natOpRefusal maxNatSize op n₁ n₂ with
      | some err => failE err
      | none =>
        match natBinOpValue op n₁ n₂ with
        | .inl x =>
          if natResultRefused maxNatSize op (.lit (.natVal x)) then
            failE natNumeralTooBig
          let r ← (if natModZero op n₂ then mkNatLitHF2 x else mkNatLitHMkF2 x)
          pure (some r)
        | .inr t =>
          let r ← mkConstWkF2 fe (if t then .boolTrueName else .boolFalseName) (← lsNilF2)
          pure (some r) : RM (Option H)) = (do let r ← binM ⟨op, 0, n₁, 0, n₂⟩ fe false; pure (some r)) := by
  unfold binM
  simp only [bind_assoc]
  congr 1
  funext m
  cases h : natOpRefusal m op n₁ n₂ with
  | some err =>
    funext s
    rfl
  | none =>
    cases h2 : natBinOpValue op n₁ n₂ with
    | inl v => simp only [bind_assoc, ite_bind']
    | inr t => simp only [bind_assoc]

/-- The `succ` arm's rest (after the tests), with its tail `succM`. -/
def sTail (k : KnotH) (fe : EnvV) (d b : Nat) : RM (Option H) := do
  let w ← k.whnf d b
  match ← rawNatLitH?F2 fe w with
  | some n => do
    let r ← succM ⟨0, n⟩ fe false
    pure (some r)
  | none => pure none

theorem rn_s_go {d e f1 b c us : Nat} {σ : RState} (hv : σ.store.viewE? e = some (.app f1 b))
    (h1 : σ.store.viewE? f1 = some (.const c us)) (hl : σ.store.viewLs? us = some [])
    (hs : wkIs fe c .natSuccName = true) (hn : natLitH σ.store fe fe.wk = true) :
    reduceNatHMkF2 k fe d e σ = sTail k fe d b σ := by
  unfold reduceNatHMkF2
  rw [view_bind_eq hv]; dsimp only; rw [view_bind_eq h1]; dsimp only
  unfold sTail
  simp only [← succ_eq fe]
  rm_simp [levelsNilQH, hl, natLitV, hs, hn]
  rfl

theorem s_none {d b w : Nat} {σ σ1 σ2 : RState} (hw : k.whnf d b σ = .ok (w, σ1))
    (hr : rawNatLitH?F2 fe w σ1 = .ok (none, σ2)) : sTail k fe d b σ = .ok (none, σ2) := by
  unfold sTail
  rm_simp [hw, hr]

/-! ## The binary arm -/

theorem rn_b_head {d e f1 b f2 a : Nat} {v2 : NodeE} {σ : RState} (hv : σ.store.viewE? e = some (.app f1 b))
    (h1 : σ.store.viewE? f1 = some (.app f2 a)) (h2 : σ.store.viewE? f2 = some v2)
    (hc : ∀ c us, v2 ≠ .const c us) : reduceNatHMkF2 k fe d e σ = .ok (none, σ) := by
  unfold reduceNatHMkF2
  refine view_bind hv ?_
  refine view_bind h1 ?_
  refine view_bind h2 ?_
  cases v2 with
  | const c us => exact absurd rfl (hc c us)
  | _ => rm_simp [id]

theorem rn_b_lv {d e f1 b f2 a c us : Nat} {σ : RState} (hv : σ.store.viewE? e = some (.app f1 b))
    (h1 : σ.store.viewE? f1 = some (.app f2 a)) (h2 : σ.store.viewE? f2 = some (.const c us))
    (hl : σ.store.viewLs? us ≠ some []) : reduceNatHMkF2 k fe d e σ = .ok (none, σ) := by
  unfold reduceNatHMkF2
  refine view_bind hv ?_
  refine view_bind h1 ?_
  refine view_bind h2 ?_
  rm_simp [levelsNilQH, hl]

/-- The head's head is a constant without levels that is none of the binary operations: the byte array arms. -/
theorem rn_b_byte {d e f1 b f2 a c us : Nat} {σ : RState} (hv : σ.store.viewE? e = some (.app f1 b))
    (h1 : σ.store.viewE? f1 = some (.app f2 a)) (h2 : σ.store.viewE? f2 = some (.const c us))
    (hl : σ.store.viewLs? us = some []) (ho : natBinOpOfH? fe c = none) :
    reduceNatHMkF2 k fe d e σ = reduceByteHF2 k fe d e σ := by
  unfold reduceNatHMkF2
  rw [view_bind_eq hv]; dsimp only; rw [view_bind_eq h1]; dsimp only; rw [view_bind_eq h2]; dsimp only
  rm_simp [levelsNilQH, hl, ho]

theorem rb_b_none {d e f1 b f2 a c us : Nat} {σ : RState} (hv : σ.store.viewE? e = some (.app f1 b))
    (h1 : σ.store.viewE? f1 = some (.app f2 a)) (h2 : σ.store.viewE? f2 = some (.const c us))
    (hl : σ.store.viewLs? us = some []) (hc : c ≠ fe.wk.get .byteArrayGetAsNatName) :
    reduceByteHF2 k fe d e σ = .ok (none, σ) := by
  unfold reduceByteHF2
  have hc' : wkIs fe c .byteArrayGetAsNatName = false := by simpa [wkIs, nameIs] using hc
  refine view_bind hv ?_
  refine view_bind h1 ?_
  refine view_bind h2 ?_
  rm_simp [levelsNilQH, hl, hc']

theorem rn_b_noop {d e f1 b f2 a c us : Nat} {σ : RState} (hv : σ.store.viewE? e = some (.app f1 b))
    (h1 : σ.store.viewE? f1 = some (.app f2 a)) (h2 : σ.store.viewE? f2 = some (.const c us))
    (hl : σ.store.viewLs? us = some []) (ho : natBinOpOfH? fe c = none) (hc : c ≠ fe.wk.get .byteArrayGetAsNatName) :
    reduceNatHMkF2 k fe d e σ = .ok (none, σ) :=
  (rn_b_byte hv h1 h2 hl ho).trans (rb_b_none hv h1 h2 hl hc)

/-- The binary arm's rest (after the tests), with its tail `binM`. -/
def bTail (k : KnotH) (fe : EnvV) (d a b : Nat) (op : NatBinOp) : RM (Option H) := do
  let w₁ ← k.whnf d a
  match ← rawNatLitH?F2 fe w₁ with
  | some n₁ => do
    let w₂ ← k.whnf d b
    match ← rawNatLitH?F2 fe w₂ with
    | some n₂ => do
      let r ← binM ⟨op, 0, n₁, 0, n₂⟩ fe false
      pure (some r)
    | none => pure none
  | none => pure none

theorem rn_b_go {d e f1 b f2 a c us : Nat} {op : NatBinOp} {σ : RState} (hv : σ.store.viewE? e = some (.app f1 b))
    (h1 : σ.store.viewE? f1 = some (.app f2 a)) (h2 : σ.store.viewE? f2 = some (.const c us))
    (hl : σ.store.viewLs? us = some []) (ho : natBinOpOfH? fe c = some op) :
    reduceNatHMkF2 k fe d e σ = bTail k fe d a b op σ := by
  unfold reduceNatHMkF2
  rw [view_bind_eq hv]; dsimp only; rw [view_bind_eq h1]; dsimp only; rw [view_bind_eq h2]; dsimp only
  unfold bTail
  simp only [← bin_eq fe]
  rm_simp [levelsNilQH, hl, ho]
  rfl

theorem b_none1 {d a b w₁ : Nat} {op : NatBinOp} {σ σ1 σ2 : RState} (hw : k.whnf d a σ = .ok (w₁, σ1))
    (hr : rawNatLitH?F2 fe w₁ σ1 = .ok (none, σ2)) : bTail k fe d a b op σ = .ok (none, σ2) := by
  unfold bTail
  rm_simp [hw, hr]

end
end ConLecheX86.F2.Prove.F7.ReduceNat
