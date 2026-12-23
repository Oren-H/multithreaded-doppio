import ConLecheX86.Prove.F11.Drv.CheckBlockTailR2L
import ConLecheX86.Prove.F11.Drv.CheckBlockSpec

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L

namespace ConLecheX86.Prove.F11.Blk.RecsNodup

variable {σ : Type}

theorem jp_unless_fail_cond {α : Type} {c : Prop} [Decidable c] {e : CheckError} {jp : Unit → AM σ α}
    {s s' : σ} {v : α} (h : (if c then jp () else ((fail e : AM σ Unit) >>= jp)) s = .ok (v, s')) :
    c ∧ jp () s = .ok (v, s') := by
  by_cases hc : c
  · exact ⟨hc, jp_unless_fail h⟩
  · rw [ite_eq_right hc] at h
    exact (fail_bind_ok h).elim

theorem if_fail_else {α : Type} {c : Prop} [Decidable c] {e : CheckError} {x : AM σ α}
    {s s' : σ} {v : α} (h : (if c then (fail e : AM σ α) else x) s = .ok (v, s')) :
    ¬c ∧ x s = .ok (v, s') := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h
    exact (fail_ok h).elim
  · exact ⟨hc, by rw [ite_eq_right hc] at h; exact h⟩

variable [IndCtx σ]

end ConLecheX86.Prove.F11.Blk.RecsNodup
