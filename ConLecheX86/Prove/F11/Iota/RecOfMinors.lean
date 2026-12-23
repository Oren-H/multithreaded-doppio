import ConLecheX86.Prove.F11.Iota.MinorsFromModel
import ConLecheX86.Prove.F11.G0.StripModel
import ConLecheX86.Prove.F11.DreadRead
import ConLecheX86.M4b.Proof.Install

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Iota.RecOfMinors

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota
open ConLecheX86.Prove.F11.G0.StripModel (stripP stripP_zero stripP_ne stripP_bind stripP_body_view
  stripPis_ok bindT bindT_some)
open ConLecheX86.Prove.F11.Dread (appArgsP appArgsP_app appArgsP_not getAppArgs_run)
open ConLecheX86.Prove.F11.Iota.MinorsFrom (minorsFrom_lt minorsFrom_ge)

set_option linter.unusedSectionVars false

/-! ## Pure facts of the strip and of a spine -/

section Pure

variable {st : Store}

theorem stripP_facts (hwf : st.WF) : ∀ (tg n : Nat) {h : Handle} {p : List Handle × Handle},
    stripP st tg n h = some p → p.1.length = n ∧ ∀ t ∈ p.1, LiveE st t
  | _, 0, h, p, hp => by
    rw [stripP_zero] at hp
    cases hp
    exact ⟨rfl, by simp⟩
  | tg, n + 1, h, p, hp => by
    cases hv : st.viewE? h with
    | none => simp [stripP, hv] at hp
    | some v =>
      cases hb : bindT tg v with
      | none => rw [stripP_ne hv hb] at hp; cases hp
      | some tb =>
        obtain ⟨t, b⟩ := tb
        rw [stripP_bind hv hb] at hp
        cases hq : stripP st tg n b with
        | none => rw [hq] at hp; cases hp
        | some q =>
          rw [hq] at hp
          simp only [Option.map_some, Option.some.injEq] at hp
          cases hp
          obtain ⟨hlen, hlive⟩ := stripP_facts hwf tg n hq
          refine ⟨by simp [hlen], fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · rcases bindT_some hb with rfl | rfl
            · exact (ConLecheX86.Prove.F11.echild2 hwf hv (Or.inr (Or.inl rfl))).1
            · exact (ConLecheX86.Prove.F11.echild2 hwf hv (Or.inr (Or.inr rfl))).1
          · exact hlive x hx

end Pure

/-! ## The readers that only read -/

section Readers

variable {σ : Type} [IndCtx σ]

end Readers

/-! ## Piece 1: the positions `minorsFrom` answers -/

section Minors

variable [I : IndCtx RState]

end Minors

/-! ## The `exprDropVars` over the major premise's parameters: the one step that writes -/

@[instance_reducible] private def noLaw [I : IndCtx RState]
    (hset : ∀ (s : RState) (st : Store), IndCtx.store (IndCtx.setStore s st) = st)
    (hbump : ∀ (s : RState), IndCtx.store (IndCtx.bumpGen s) = IndCtx.store s) :
    ConLecheX86.Link.Ind.IndLaw RState where
  KOK := fun _ _ _ _ => False
  spec := by
    constructor <;> intros <;>
      first | trivial | exact hset _ _ | exact hbump _ | exact False.elim (by assumption)

/-! ## Piece 2: the frame's prefix has exactly `rP` entries, and every entry of both lists is live -/

section Frame

variable [I : IndCtx RState]

end Frame

/-! ## Piece 3: the read past the motive's head, and the three facts -/

section Read

variable [I : IndCtx RState]

end Read

end ConLecheX86.Prove.F11.Iota.RecOfMinors
