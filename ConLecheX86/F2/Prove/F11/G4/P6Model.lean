-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.Prove.F11.DreadRead
import ConLecheX86.M4b.GenRec
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.P6Model

open ConLecheX86.Model
open_if_ns ConLecheX86.Model.Store
open ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.G4.P6
open_if_ns ConLecheX86.Prove.F11.G4.P6
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P6

open ConLecheX86.Prove.F11.Dread (fvarTyP fvarTypeD_run)

variable {σ : Type} [IndCtx σ]

/-- **The type of slot `s`** (`slotsGo`'s first step): a motive's type at the count of the motives before it, or
the minor premise of the first generated constructor of its class with its name (`none` when there is none). -/
noncomputable def slotTy (g : ClassGen) (s : Nat) (sl : ClassSlot) : AM σ (Option Handle) :=
  match sl with
  | .motive _ =>
    g.motiveTyF2 ((g.slots.take s).filter fun s' => match s' with | .motive _ => true | _ => false).length (g.nP + s)
  | .minor c C _ =>
    match (g.ctors.getD c []).find? (·.cv.name == C) with
    | none => pure none
    | some x => g.minorTyF2 c x (g.nP + s)

theorem slotTy_motive (g : ClassGen) (s : Nat) (k : ClassKey) :
    slotTy (σ := σ) g s (.motive k) = g.motiveTyF2 ((g.slots.take s).filter ConLecheX86.Prove.F11.G4.P6.isMot).length (g.nP + s) := by
  simp only [slotTy]
  congr 3

theorem slotTy_minor (g : ClassGen) (s c C : Nat) (ihs : List (Nat × Nat)) :
    slotTy (σ := σ) g s (.minor c C ihs) =
      match (g.ctors.getD c []).find? (·.cv.name == C) with
      | none => pure none
      | some x => g.minorTyF2 c x (g.nP + s) := rfl

theorem slotsGo_cons (g : ClassGen) (s : Nat) (sl : ClassSlot) (sls : List ClassSlot) :
    ClassGen.prefixBinders.slotsGoF2 (σ := σ) g s (sl :: sls) = (do
      match ← slotTy g s sl with
      | none => pure none
      | some ty =>
        match ← ClassGen.prefixBinders.slotsGoF2 g (s + 1) sls with
        | none => pure none
        | some rest => pure (some (ty :: rest))) := by
  cases sl with
  | motive k => rfl
  | minor c C ihs =>
    rw [ClassGen.prefixBinders.slotsGoF2.eq_3, slotTy_minor]
    cases hf : List.find? (fun x : ClassCtor => x.cv.name == C) (g.ctors.getD c []) <;> rfl

/-- **What the slot loop has done after `n` slots** (types `acc`, state `sn`): every continuation of the model
from `sn` on the rest is a run of the whole from `s0`. -/
def SDone (g : ClassGen) (s0 : σ) (n : Nat) (sn : σ) (acc : List Handle) : Prop :=
  ∀ v s', (ClassGen.prefixBinders.slotsGoF2 g n (g.slots.drop n)).run sn = .ok (v, s') →
    (ClassGen.prefixBinders.slotsGoF2 g 0 g.slots).run s0 = .ok (v.map (acc ++ ·), s')

theorem SDone.zero (g : ClassGen) (s0 : σ) : SDone g s0 0 s0 [] := by
  intro v s' h
  rw [List.drop_zero] at h
  rw [h]; cases v <;> rfl

theorem SDone.step {g : ClassGen} {s0 sn s1 : σ} {n : Nat} {acc : List Handle} {ty : Handle}
    (hn : n < g.slots.length) (hd : SDone g s0 n sn acc)
    (ht : (slotTy g n g.slots[n]).run sn = .ok (some ty, s1)) : SDone g s0 (n + 1) s1 (acc ++ [ty]) := by
  intro v s' h
  have e : g.slots.drop n = g.slots[n] :: g.slots.drop (n + 1) := List.drop_eq_getElem_cons hn
  have h2 : (ClassGen.prefixBinders.slotsGoF2 g n (g.slots.drop n)).run sn = .ok (v.map (ty :: ·), s') := by
    rw [e, slotsGo_cons, StateT.run_bind, ht]
    show (do let r ← (ClassGen.prefixBinders.slotsGoF2 g (n + 1) (g.slots.drop (n + 1))).run s1; _) = _
    rw [h]
    cases v <;> rfl
  rw [hd _ _ h2]
  cases v <;> simp

theorem SDone.stop {g : ClassGen} {s0 sn s1 : σ} {n : Nat} {acc : List Handle}
    (hn : n < g.slots.length) (hd : SDone g s0 n sn acc)
    (ht : (slotTy g n g.slots[n]).run sn = .ok (Option.none, s1)) :
    (ClassGen.prefixBinders.slotsGoF2 g 0 g.slots).run s0 = .ok (Option.none, s1) := by
  have e : g.slots.drop n = g.slots[n] :: g.slots.drop (n + 1) := List.drop_eq_getElem_cons hn
  have h2 : (ClassGen.prefixBinders.slotsGoF2 g n (g.slots.drop n)).run sn = .ok (Option.none, s1) := by
    rw [e, slotsGo_cons, StateT.run_bind, ht]; rfl
  exact hd _ _ h2

theorem SDone.last {g : ClassGen} {s0 sn : σ} {acc : List Handle} (hd : SDone g s0 g.slots.length sn acc) :
    (ClassGen.prefixBinders.slotsGoF2 g 0 g.slots).run s0 = .ok (some acc, sn) := by
  have := hd (some []) sn (by rw [List.drop_length]; rfl)
  simpa using this

/-- **The whole**: the parameters' binders, then the slots. -/
theorem prefixBinders_run {g : ClassGen} {s s' : σ} {v : Option (List Handle)}
    (hp : ∀ x ∈ g.params, ((IndCtx.store s).viewE? x).isSome)
    (hs : (ClassGen.prefixBinders.slotsGoF2 g 0 g.slots).run s = .ok (v, s')) :
    (g.prefixBindersF2).run s = .ok (v.map (g.params.map (fvarTyP (IndCtx.store s)) ++ ·), s') := by
  rw [ClassGen.prefixBindersF2, StateT.run_bind, ConLecheX86.Prove.F11.G4.P6.binders_run g s g.params hp]
  show (do let r ← (ClassGen.prefixBinders.slotsGoF2 g 0 g.slots).run s; _) = _
  rw [hs]
  cases v <;> rfl

end ConLecheX86.F2.Prove.F11.G4.P6
