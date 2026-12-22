import ConLecheX86.M4b.Install

namespace ConLecheX86.Prove.F11.Blk.RecFireLv

open ConLecheX86.Model ConLecheX86.Model.Ind

theorem amBind_ok_inv {σ α β : Type} {m : AM σ α} {f : α → AM σ β} {s s' : σ} {v : β}
    (h : (m >>= f) s = .ok (v, s')) : ∃ w s1, m s = .ok (w, s1) ∧ f w s1 = .ok (v, s') := by
  have e : (m >>= f) s = (do let p ← m s; f p.1 p.2 : Except Exit (β × σ)) := rfl
  rw [e] at h
  cases hm : m s with
  | error e => rw [hm] at h; cases h
  | ok p => rw [hm] at h; exact ⟨p.1, p.2, rfl, h⟩

end ConLecheX86.Prove.F11.Blk.RecFireLv
