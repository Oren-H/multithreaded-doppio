import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F11.G0.Code
import ConLecheX86.Prove.F11.G0.PiResult
import ConLecheX86.Prove.F11.WalkArena
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.Prove.F1.ValBase
import ConLecheX86.M4b.Proof.Facts.ExprOps
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.Prove.Store.Bits
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind

set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.G0.PiBinders

open ConLecheX86.Prove.F11.G0.PiBindersCode (code)
open ConLecheX86.Prove.F11.WalkPureAux (kids lt3 lt_fuel fuel_lt ok_bind)
open ConLecheX86.Link.Ind.Facts (ExprOpsAux.tagOf_apply ExprOpsAux.viewBind_apply)

/-- The domains of the leading `forallE` binders of the term at `h` (outermost first) and the first body that is no
`forallE` (M4b `piBinders`'s value). -/
def piBindP (st : Store) (h : Handle) : List Handle × Handle :=
  match st.viewE? h with
  | some (.forallE ty b) => if hc : b < h then (ty :: (piBindP st b).1, (piBindP st b).2) else ([], h)
  | _ => ([], h)
termination_by h
decreasing_by all_goals exact hc

theorem piBindP_pi {st : Store} {h ty b : Handle} (hv : st.viewE? h = some (.forallE ty b)) (hb : b < h) :
    piBindP st h = (ty :: (piBindP st b).1, (piBindP st b).2) := by
  rw [piBindP.eq_1, hv]; exact dite_eq_left hb

theorem piBindP_other {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hna : ∀ ty b, v ≠ .forallE ty b) : piBindP st h = ([], h) := by
  rw [piBindP.eq_1, hv]
  cases v <;> first | rfl | exact absurd rfl (hna _ _)

variable {σ : Type} [IndCtx σ]

/-- **M4b's `piBinders` is total** on an expression node of a well-formed store below `3 * fuel`: it answers the
memo-free value and leaves the state as it was. -/
theorem piBinders_runP {s : σ} (hwf : (IndCtx.store s).WF) : ∀ (fuel : Nat) (h : Handle),
    ((IndCtx.store s).viewE? h).isSome = true → h < 3 * fuel →
    (piBinders (σ := σ) fuel h).run s = .ok (piBindP (IndCtx.store s) h, s)
  | 0, h, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | fuel + 1, h, hvs, hlt => by
    obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hvs
    have hk := kids hwf hv
    rw [piBinders.eq_2, StateT.run_bind]
    rw [show (tagOf h : AM σ ETag).run s = .ok (ConLecheX86.Link.Ind.Facts.ExprOpsAux.tagV w, s) by
      show (tagOf h : AM σ ETag) s = _
      rw [ExprOpsAux.tagOf_apply, hv]]
    rw [ok_bind]
    cases w with
    | forallE ty b =>
      obtain ⟨-, ⟨hb, hb3⟩⟩ := hk
      rw [piBindP_pi hv (lt3 hb3)]
      simp only [ConLecheX86.Link.Ind.Facts.ExprOpsAux.tagV, beq_self_eq_true, ↓reduceIte, StateT.run_bind]
      rw [show (viewBind h : AM σ (Option (Handle × Handle))).run s = .ok (some (ty, b), s) by
        show (viewBind h : AM σ (Option (Handle × Handle))) s = _
        rw [ExprOpsAux.viewBind_apply, hv]]
      rw [ok_bind]
      simp only [StateT.run_bind]
      rw [piBinders_runP hwf fuel b hb (fuel_lt hb3 hlt), ok_bind]
      rfl
    | bvar _ => rw [piBindP_other hv (by intro _ _ h; cases h)]; rfl
    | fvar _ _ => rw [piBindP_other hv (by intro _ _ h; cases h)]; rfl
    | sort _ => rw [piBindP_other hv (by intro _ _ h; cases h)]; rfl
    | const _ _ => rw [piBindP_other hv (by intro _ _ h; cases h)]; rfl
    | app _ _ => rw [piBindP_other hv (by intro _ _ h; cases h)]; rfl
    | lam _ _ => rw [piBindP_other hv (by intro _ _ h; cases h)]; rfl
    | letE _ _ _ => rw [piBindP_other hv (by intro _ _ h; cases h)]; rfl
    | natLit _ => rw [piBindP_other hv (by intro _ _ h; cases h)]; rfl
    | strLit _ => rw [piBindP_other hv (by intro _ _ h; cases h)]; rfl
    | proj _ _ _ => rw [piBindP_other hv (by intro _ _ h; cases h)]; rfl

/-- At the contract's fuel: `e < 2^32`. -/
theorem piBinders_core {s : σ} (hwf : (IndCtx.store s).WF) {e : Nat}
    (hv : ((IndCtx.store s).viewE? e).isSome = true) (h32 : e < 2 ^ 32) :
    (piBinders (σ := σ) coreWalkFuel e) s = .ok (piBindP (IndCtx.store s) e, s) :=
  piBinders_runP hwf coreWalkFuel e hv (lt_fuel h32)

/-! ## The cut table -/

open ConLecheX86.Prove.Store (ArenaOK FieldsOK pack fld pack_toNat)
open ConLecheX86.Prove.F11 (IbRoom IbRoomOK IbRoomAcc IbList round8)
open ConLecheX86.Prove.F11.G0.PiResult (node_facts tag_byte tag_pi_iff)
open ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1 (end_mem)

variable [XHost]

omit [XHost] in
/-- `andq $4` on a 4-aligned word: its bit 2, i.e. the word mod 8. -/
theorem and4_toNat (p : BitVec 64) (h4 : p.toNat % 4 = 0) : (p &&& 4#64).toNat = p.toNat % 8 := by
  rw [BitVec.toNat_and]
  have hm : (4#64).toNat = (2 ^ 1 - 1) <<< 2 := by decide
  rw [hm, ConLecheX86.Prove.Store.and_mask]
  omega

omit [XHost] in
theorem round8_4 (n : Nat) : round8 (4 * n) = 4 * n + 4 * n % 8 := by
  unfold round8; omega

end ConLecheX86.Prove.F11.G0.PiBinders
