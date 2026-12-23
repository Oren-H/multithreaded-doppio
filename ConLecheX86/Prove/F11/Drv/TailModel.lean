import ConLecheX86.M4b.BlockTail
import ConLecheX86.M4b.Ovl
import ConLecheX86.Prove.F7.KFacts

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.Prove.F11.Drv.TailModel

/-- `consBlockRecsBareTemp` pushes one entry per generated recursor and saves one row per push. -/
theorem crbt_shape (p : BlockShape) :
    ∀ (m : Nat) (gs : List (CValH × TargetMajor × List Handle)) (fe : EnvV) (prevs : List (Handle × Option CInfoH)),
      ∃ ys : List CInfoH, ys.length = gs.length ∧
        (consBlockRecsBareTemp p m gs fe prevs).1 = { fe with ovl := ys ++ fe.ovl } ∧
        (consBlockRecsBareTemp p m gs fe prevs).2.length = prevs.length + gs.length
  | _, [], fe, prevs => ⟨[], rfl, by simp [consBlockRecsBareTemp], by simp [consBlockRecsBareTemp]⟩
  | m, (cv, M, hs) :: rest, fe, prevs => by
    obtain ⟨ys, hl, h1, h2⟩ := crbt_shape p (m + 1) rest
      (fe.push (.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m) false [])) (prevs ++ [(cv.name, none)])
    refine ⟨ys ++ [.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m) false []], ?_, ?_, ?_⟩
    · simp [hl]
    · simp only [consBlockRecsBareTemp]
      rw [h1]
      simp [EnvV.push, EnvV.pushOvl]
    · simp only [consBlockRecsBareTemp]
      rw [h2]
      simp; omega

/-- **L1: the view the tail returns is the view of `checkBlockRec`'s answer.** -/
theorem tail_fe3 (p : BlockShape) (gs : List (CValH × TargetMajor × List Handle)) (fe : EnvV) (a b : Bool) :
    (((consBlockRecsBareTemp p 0 gs fe []).2.foldr (fun (n, prev) acc => acc.popTemp n prev)
        (consBlockRecsBareTemp p 0 gs fe []).1).setFlags a b) = fe := by
  obtain ⟨ys, hl, h1, h2⟩ := crbt_shape p 0 gs fe []
  rw [EnvV.foldr_popTemp, h1, h2]
  simp only [EnvV.setFlags, List.length_nil, Nat.zero_add]
  rw [← hl, List.drop_left]

/-- **L1, the text's side: `ovl_pop_to` at the count before the pushes** gives the same view. -/
theorem tail_pop (p : BlockShape) (gs : List (CValH × TargetMajor × List Handle)) (fe : EnvV) :
    (consBlockRecsBareTemp p 0 gs fe []).1.popOvlTo fe.ovl.length = fe := by
  obtain ⟨ys, hl, h1, _⟩ := crbt_shape p 0 gs fe []
  rw [h1]
  simp only [EnvV.popOvlTo, List.length_append]
  rw [Nat.add_sub_cancel, List.drop_left]

section Flags

variable {σ : Type} [IndCtx σ]

/-- **L3, no declared flags**: nothing is read. -/
theorem checkBlockFlags_none (q : BlockPass) (h : q.p.flags = none) :
    (checkBlockFlags q : AM σ Unit) = pure () := by
  unfold checkBlockFlags; rw [h]

theorem checkBlockFlags_some (q : BlockPass) {f} (h : q.p.flags = some f) :
    (checkBlockFlags q : AM σ Unit) = (do let isRec ← blockIsRec q.p; blockFlagsCheck q.p isRec q.cls q.env1) := by
  unfold checkBlockFlags; rw [h]

end Flags

/-! ## The whole model as the text's sequence of calls -/

section Whole

open ConLecheX86.Prove.F7

end Whole

end ConLecheX86.Prove.F11.Drv.TailModel
