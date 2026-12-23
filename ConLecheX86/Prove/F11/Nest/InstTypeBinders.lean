import ConLecheX86.Prove.F11.G0.PiBinders
import ConLecheX86.Prove.F7.Knot

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.Prove.F11.Nest.InstTypeBinders

open ConLecheX86.Prove.F11.G0.PiBinders (piBindP piBindP_pi piBindP_other piBinders_core)
open ConLecheX86.Prove.F11.WalkPureAux (kids lt3)
open ConLecheX86.Prove.F7 (LiveE)

private theorem lt32 {c h : Nat} (hc : c + 3 ≤ h) (h32 : h < 2 ^ 32) : c < 2 ^ 32 := by omega

/-- **The memo-free value of `piBinders` at a live node below `2^32`**: every domain of the leading `forallE`
binders, and the first body that is no `forallE`, is a live expression node below `2^32`. -/
theorem piBindP_live {st : Store} (hwf : st.WF) : ∀ h : Handle, (st.viewE? h).isSome = true → h < 2 ^ 32 →
    (∀ b ∈ (piBindP st h).1, (st.viewE? b).isSome = true ∧ b < 2 ^ 32) ∧
      (st.viewE? (piBindP st h).2).isSome = true ∧ (piBindP st h).2 < 2 ^ 32 := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro hvs h32
    obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hvs
    have hk := kids hwf hv
    cases w with
    | forallE ty b =>
      obtain ⟨⟨hty, hty3⟩, ⟨hb, hb3⟩⟩ := hk
      rw [piBindP_pi hv (lt3 hb3)]
      obtain ⟨ihl, ihr, ihr32⟩ := ih b (lt3 hb3) hb (lt32 hb3 h32)
      refine ⟨?_, ihr, ihr32⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hty, lt32 hty3 h32⟩
      · exact ihl _ hx
    | bvar _ => rw [piBindP_other hv (by intro _ _ hh; cases hh)]; exact ⟨by simp, hvs, h32⟩
    | fvar _ _ => rw [piBindP_other hv (by intro _ _ hh; cases hh)]; exact ⟨by simp, hvs, h32⟩
    | sort _ => rw [piBindP_other hv (by intro _ _ hh; cases hh)]; exact ⟨by simp, hvs, h32⟩
    | const _ _ => rw [piBindP_other hv (by intro _ _ hh; cases hh)]; exact ⟨by simp, hvs, h32⟩
    | app _ _ => rw [piBindP_other hv (by intro _ _ hh; cases hh)]; exact ⟨by simp, hvs, h32⟩
    | lam _ _ => rw [piBindP_other hv (by intro _ _ hh; cases hh)]; exact ⟨by simp, hvs, h32⟩
    | letE _ _ _ => rw [piBindP_other hv (by intro _ _ hh; cases hh)]; exact ⟨by simp, hvs, h32⟩
    | natLit _ => rw [piBindP_other hv (by intro _ _ hh; cases hh)]; exact ⟨by simp, hvs, h32⟩
    | strLit _ => rw [piBindP_other hv (by intro _ _ hh; cases hh)]; exact ⟨by simp, hvs, h32⟩
    | proj _ _ _ => rw [piBindP_other hv (by intro _ _ hh; cases hh)]; exact ⟨by simp, hvs, h32⟩

variable {σ : Type} [IndCtx σ]

/-- **What a caller of `ib_pi_binders` may assume of the answer** (`G0.piBindersC`'s `res` form): every binder is a
live expression node below `2^32`, and so is the body. -/
theorem piBinders_live {s : σ} (hwf : (IndCtx.store s).WF) {e : Nat}
    (hv : ((IndCtx.store s).viewE? e).isSome = true) (h32 : e < 2 ^ 32) {bs : List Handle} {r : Handle}
    (hrun : (piBinders (σ := σ) coreWalkFuel e) s = .ok ((bs, r), s)) :
    (∀ b ∈ bs, LiveE (IndCtx.store s) b ∧ b < 2 ^ 32) ∧ LiveE (IndCtx.store s) r ∧ r < 2 ^ 32 := by
  have hc := piBinders_core (σ := σ) hwf hv h32
  rw [hrun] at hc
  have hpair : (bs, r) = piBindP (IndCtx.store s) e := by
    injection hc with hc'
    exact congrArg Prod.fst hc'
  have h := piBindP_live hwf e hv h32
  rw [← hpair] at h
  exact h

end ConLecheX86.Prove.F11.Nest.InstTypeBinders
