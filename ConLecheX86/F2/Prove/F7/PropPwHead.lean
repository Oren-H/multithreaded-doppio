import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.PropIrrel
import ConLecheX86.Prove.F7.Infer.ProjModel
import ConLecheX86.F2.Gen.OpenIf

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

theorem proofPWGo_head {fe : EnvV} {σ : RState} : ∀ (n : Nat) (a h : Handle), a < n → Red.appFnS σ.store a = some h → M3c.proofPWGoLH fe a σ = M3c.proofPWGoLH fe h σ
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, a, h, hn, hh => by
    rw [Red.appFnS.eq_def] at hh
    split at hh
    · rename_i f x hv
      split at hh
      · rename_i hlt
        rw [M3c.proofPWGoLH, ConLecheX86.Prove.F7.RM.bind_ok (ConLecheX86.Prove.F7.Infer.Body.Proj.viewE_ok' hv)]
        show (if f < a then M3c.proofPWGoLH fe f else _ : RM _) σ = _
        rw [ite_eq_left hlt]
        exact proofPWGo_head n f h (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hn)) hh
      · cases hh
    · cases hh; rfl
    · cases hh

theorem bind_run {α β : Type} {x y : RM α} {f : α → RM β} {σ : RState} (h : x σ = y σ) : (x >>= f) σ = (y >>= f) σ := by
  show (x σ >>= fun p => f p.1 p.2) = (y σ >>= fun p => f p.1 p.2)
  rw [h]

/-- **The question about an application is the question about its head**: the same answer, the same state. -/
theorem proofPW_head {fe : EnvV} {σ : RState} {a h : Handle} (hh : Red.appFnS σ.store a = some h) : M3c.proofPWLHF2 fe a σ = M3c.proofPWLHF2 fe h σ := by
  unfold M3c.proofPWLHF2
  exact bind_run (proofPWGo_head (a + 1) a h (Nat.lt_succ_self a) hh)

/-- The end of a spine is a node. -/
theorem appFnS_end {st : Store} : ∀ (n : Nat) (a h : Handle), a < n → Red.appFnS st a = some h → (st.viewE? h).isSome
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, a, h, hn, hh => by
    rw [Red.appFnS.eq_def] at hh
    split at hh
    · split at hh
      · rename_i hlt
        exact appFnS_end n _ h (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hn)) hh
      · cases hh
    · rename_i v _ hv
      cases hh
      rw [hv]; rfl
    · cases hh

/-- An application keeps its head in every larger store. -/
theorem appFnS_ext {st st' : Store} (hx : st.Ext st') : ∀ (n : Nat) (a h : Handle), a < n → Red.appFnS st a = some h → Red.appFnS st' a = some h
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, a, h, hn, hh => by
    rw [Red.appFnS.eq_def] at hh ⊢
    split at hh
    · rename_i f x hv
      rw [hx.viewE? hv]
      split at hh
      · rename_i hlt
        show (if f < a then Red.appFnS st' f else none) = some h
        rw [ite_eq_left hlt]
        exact appFnS_ext hx n f h (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hn)) hh
      · cases hh
    · rename_i v hna hv
      cases hh
      rw [hx.viewE? hv]
      cases v <;> first | rfl | exact absurd rfl (hna _ _)
    · cases hh

end ConLecheX86.F2.Prove.F7
