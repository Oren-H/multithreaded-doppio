import ConLecheX86.F2.Prove.F11.Strict.Head
import ConLecheX86.F2.Prove.Head.RawF
import ConLecheX86.F2.Prove.Walk.LrGrow
import ConLecheX86.F2.Models.Head.Counts

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Link.Head
open ConLecheX86.Prove.F11.Strict
open ConLecheX86.Prove.F11.EnvKeepRead (DeclFlags)
open ConLecheX86.Prove.F11.OpenRun (bind_run)
open ConLecheX86.F2.Prove.F7.InstLr (lrH named)
open ConLecheX86.F2.Prove.F7.Infer.Body.App (rawMtH)

namespace ConLecheX86.F2.Prove.F11.Strict.Raw

variable {d : Nat}

/-- **The one walk.** -/
theorem st_lrH (fe : EnvV) (L t : Handle) (args : Array Handle) : St d (lrH fe L t args) := by
  unfold lrH
  refine st_bind (rd_Red_view L) (fun v => ?_)
  split
  · refine st_bind (Defeq.st_linkC fe _) (fun o => ?_)
    split
    · split
      · exact st_bind (rd_Red_lsView _) (fun vs => st_runW fun _ _ _ h => DeclFlags.ctx (ConLecheX86.F2.Prove.Walk.Lr.topF_declFlags h))
      · exact st_throw _
    · exact st_throw _
  · exact st_throw _

/-- The counts' table with one entry written. -/
def cntPut (c : Handle) (s : RState) (n : Nat) : RState := { s with hm := { s.hm with counts := s.hm.counts.set (cntIx c) (cntW c n) } }

theorem askRawM_run (c : Handle) (s : RState) :
    askRawM c s = if (s.hm.counts.getD (cntIx c) 0#64).toNat % 2 ^ 32 = c then
        (if (s.hm.counts.getD (cntIx c) 0#64).toNat / 2 ^ 32 < 3 then .ok (true, cntPut c s ((s.hm.counts.getD (cntIx c) 0#64).toNat / 2 ^ 32 + 1)) else .ok (false, s))
      else .ok (true, cntPut c s 1) := by
  unfold askRawM
  rw [bind_run (show (get : RM RState) s = .ok (s, s) from rfl)]
  dsimp only
  split
  · split <;> rfl
  · rfl

/-- **The counts' question.** -/
theorem st_askRawM (c : Handle) : St d (askRawM c) := fun s s' v hs h => by
  have hp : ∀ n, Kept d s (cntPut c s n) := fun _ => ⟨hs, .refl _ _, .refl _ _⟩
  rw [askRawM_run] at h
  by_cases h1 : (s.hm.counts.getD (cntIx c) 0#64).toNat % 2 ^ 32 = c
  · rw [ite_eq_left h1] at h
    by_cases h2 : (s.hm.counts.getD (cntIx c) 0#64).toNat / 2 ^ 32 < 3
    · rw [ite_eq_left h2] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      refine ⟨hp _, fun _ => ⟨?_, rfl⟩⟩
      rw [askRawM_run]; exact (ite_eq_left h1).trans (ite_eq_left h2)
    · rw [ite_eq_right h2] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      refine ⟨.refl hs, fun _ => ⟨?_, rfl⟩⟩
      rw [askRawM_run]; exact (ite_eq_left h1).trans (ite_eq_right h2)
  · rw [ite_eq_right h1] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    refine ⟨hp _, fun _ => ⟨?_, rfl⟩⟩
    rw [askRawM_run]; exact ite_eq_right h1

/-- **The match only reads.** -/
theorem st_rawMtH (fe : EnvV) (hd dom : Handle) (acc : Array Handle) (ta : Handle) : St d (rawMtH fe hd dom acc ta) := fun s s' v hs h => by
  obtain ⟨b, e1, e2⟩ : ∃ b, rawMtH fe hd dom acc ta s = .ok (b, s) ∧ rawMtH fe hd dom acc ta (up s) = .ok (b, up s) := by
    have hup : (up s).store = s.store := rfl
    cases h1 : s.store.viewE? hd with
    | none => exact ⟨false, by simp only [rawMtH, h1], by simp only [rawMtH, hup, h1]⟩
    | some v =>
      cases v with
      | const nm us =>
        cases h2 : s.store.viewLs? us with
        | none => exact ⟨false, by simp only [rawMtH, h1, h2], by simp only [rawMtH, hup, h1, h2]⟩
        | some usL =>
          cases h3 : fe.base.findH s.store nm with
          | none => exact ⟨false, by simp only [rawMtH, h1, h2, h3], by simp only [rawMtH, hup, h1, h2, h3]⟩
          | some c => exact ⟨_, by simp only [rawMtH, h1, h2, h3]; rfl, by simp only [rawMtH, hup, h1, h2, h3]⟩
      | _ => exact ⟨false, by simp only [rawMtH, h1], by simp only [rawMtH, hup, h1]⟩
  rw [e1] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  exact ⟨.refl hs, fun _ => ⟨e2, rfl⟩⟩

theorem stRaw_rawF : Infer.StRaw ConLecheX86.F2.Prove.Head.rawF where
  first := fun fe h => st_constTyFirst fe h
  mark := fun h => st_markConstTy h
  lr := fun fe h t acc => st_lrH fe h t acc
  mt := fun fe h dom acc ta => st_rawMtH fe h dom acc ta

end ConLecheX86.F2.Prove.F11.Strict.Raw
