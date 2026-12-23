import ConLecheX86.Prove.F11.Tbl.Contracts
import ConLecheX86.Prove.F11.Tier
import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F11.G0.Contracts2
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F11.WalkArena
import ConLecheX86.M4b.Proof.Install
import X86WP.Mech.Conseq
import ConLecheX86.M4b.Proof.Rerun
import ConLecheX86.M4b.Proof.Facts.Rel

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Compose.Bridge

/-- con-leche's opener: one free variable per binder. -/
theorem cl_openPisAtFvars_fvars : ∀ (n : Nat) {e : ConLeche.Expr} {i : Nat} {xs : List ConLeche.Expr}
    {x : ConLeche.Expr}, ConLeche.openPisAtFvars n e i = some (xs, x) →
      xs.length = n ∧ ∀ y ∈ xs, ∃ j ty, y = .fvar j ty
  | 0, e, i, xs, x, h => by
    simp only [ConLeche.openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun y hy => nomatch hy⟩
  | n + 1, e, i, xs, x, h => by
    cases e with
    | forallE dom body =>
      simp only [ConLeche.openPisAtFvars] at h
      split at h
      · rename_i fvs e' hop
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hl, hv⟩ := cl_openPisAtFvars_fvars n hop
        refine ⟨by simp [hl], fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨i, dom, rfl⟩
        · exact hv y hy
      · exact absurd h (by simp)
    | _ => simp [ConLeche.openPisAtFvars] at h

/-- An `Option` `mapM` that succeeds keeps the length and gives an answer for each member. -/
theorem mapM_option_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {ys : List β}, l.mapM f = some ys → l.length = ys.length ∧ ∀ a ∈ l, ∃ b ∈ ys, f a = some b
  | [], ys, h => by
    simp only [List.mapM_nil] at h
    cases h
    exact ⟨rfl, fun a ha => nomatch ha⟩
  | a :: l, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    obtain ⟨hl, hm⟩ := mapM_option_some hbs
    refine ⟨by simp [hl], fun a' ha' => ?_⟩
    rcases List.mem_cons.mp ha' with rfl | ha'
    · exact ⟨b, List.mem_cons_self .., hb⟩
    · obtain ⟨b', hb', e'⟩ := hm a' ha'
      exact ⟨b', List.mem_cons_of_mem _ hb', e'⟩

end ConLecheX86.Compose.Bridge
