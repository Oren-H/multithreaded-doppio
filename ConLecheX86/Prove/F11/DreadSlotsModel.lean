-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.Prove.F11.DreadRead
import ConLecheX86.Prove.F11.DreadRecords
import ConLecheX86.M3a.RedBase

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ConLecheX86.Prove.F11.Dread.SlotsModel

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Dread
open ConLecheX86.Prove.F11.WalkPureAux

/-! ## The motive positions -/

/-- The motive positions after one more slot. -/
def snocPos (sl : ClassSlot) (j : Nat) : List Nat :=
  match sl with
  | .motive _ => [j]
  | .minor _ _ _ => []

theorem motPosOf_snoc (sls : List ClassSlot) (sl : ClassSlot) :
    motPosOf (sls ++ [sl]) = motPosOf sls ++ snocPos sl sls.length := by
  unfold motPosOf
  rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append]
  congr 1
  · apply List.filter_congr
    intro s hs
    rw [List.mem_range] at hs
    rw [List.getElem?_append_left hs]
  · cases sl <;> simp [snocPos]

theorem motPosOf_snoc_motive (sls : List ClassSlot) (k : ClassKey) :
    motPosOf (sls ++ [.motive k]) = motPosOf sls ++ [sls.length] := motPosOf_snoc sls _

theorem motPosOf_snoc_minor (sls : List ClassSlot) (c : Nat) (cn : Handle) (ihs : List (Nat × Nat)) :
    motPosOf (sls ++ [.minor c cn ihs]) = motPosOf sls := by
  rw [motPosOf_snoc]; simp [snocPos]

theorem motPosOf_lt {sls : List ClassSlot} {x : Nat} (h : x ∈ motPosOf sls) : x < sls.length := by
  unfold motPosOf at h
  exact List.mem_range.1 (List.mem_filter.1 h).1

theorem motPosOf_length_le (sls : List ClassSlot) : (motPosOf sls).length ≤ sls.length := by
  unfold motPosOf
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (List.length_range ..))

theorem motPosOf_nil : motPosOf [] = [] := rfl

/-- The motive positions read back from their u32 cells. -/
theorem posOf_u32s {l : List Nat} (h : ∀ x ∈ l, x < 2 ^ 32) :
    (l.map (BitVec.ofNat 32)).map BitVec.toNat = l := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id l]
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp, BitVec.toNat_ofNat, id]
  exact Nat.mod_eq_of_lt (h x hx)

/-! ## The pure readings -/

/-- The arguments of a spine are expression nodes below it. -/
theorem appArgsP_live {st : Store} (hwf : st.WF) (h : Handle) (hl : LiveX st h) :
    ∀ t ∈ appArgsP st h, LiveX st t ∧ t < h := by
  obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hl
  cases w with
  | app f a =>
    obtain ⟨⟨hf, hf3⟩, ⟨ha, ha3⟩⟩ := kids hwf hv
    rw [appArgsP_app hv (lt3 hf3)]
    intro u hu
    rcases List.mem_append.1 hu with hu | hu
    · have := appArgsP_live hwf f hf u hu
      exact ⟨this.1, Nat.lt_trans this.2 (lt3 hf3)⟩
    · rw [List.mem_singleton.1 hu]; exact ⟨ha, lt3 ha3⟩
  | _ =>
    rw [appArgsP_not (by intro f a h; cases h.symm.trans hv)]
    intro u hu; cases hu
termination_by h
decreasing_by exact lt3 hf3

/-- A spine has fewer arguments than its handle. -/
theorem appArgsP_length {st : Store} (hwf : st.WF) (h : Handle) (hl : LiveX st h) :
    (appArgsP st h).length ≤ h := by
  obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hl
  cases w with
  | app f a =>
    obtain ⟨⟨hf, hf3⟩, -⟩ := kids hwf hv
    rw [appArgsP_app hv (lt3 hf3), List.length_append, List.length_singleton]
    have := appArgsP_length hwf f hf
    have h3 := lt3 hf3
    omega
  | _ =>
    rw [appArgsP_not (by intro f a h; cases h.symm.trans hv)]
    exact Nat.zero_le _
termination_by h
decreasing_by exact lt3 hf3

/-! ## M3a's spine readers -/

theorem appFnS_eq {st : Store} (hwf : st.WF) (h : Handle) (hl : LiveX st h) :
    Red.appFnS st h = some (appFnP st h) := by
  obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hl
  cases w with
  | app f a =>
    obtain ⟨⟨hf, hf3⟩, -⟩ := kids hwf hv
    rw [Red.appFnS.eq_1, hv, appFnP_app hv (lt3 hf3)]
    simp only [lt3 hf3, ↓reduceIte]
    exact appFnS_eq hwf f hf
  | _ =>
    rw [Red.appFnS.eq_1, hv, appFnP_not (by intro f a h; cases h.symm.trans hv)]
termination_by h
decreasing_by exact lt3 hf3

theorem numArgsS_eq {st : Store} (hwf : st.WF) (h : Handle) (hl : LiveX st h) (n : Nat) :
    Red.numArgsS st h n = some ((appArgsP st h).length + n) := by
  obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hl
  cases w with
  | app f a =>
    obtain ⟨⟨hf, hf3⟩, -⟩ := kids hwf hv
    rw [Red.numArgsS.eq_1, hv, appArgsP_app hv (lt3 hf3)]
    simp only [lt3 hf3, ↓reduceIte]
    rw [numArgsS_eq hwf f hf (n + 1), List.length_append, List.length_singleton]
    congr 1; omega
  | _ =>
    rw [Red.numArgsS.eq_1, hv, appArgsP_not (by intro f a h; cases h.symm.trans hv)]
    simp
termination_by h
decreasing_by exact lt3 hf3

theorem appArgsAccS_eq {st : Store} (hwf : st.WF) (h : Handle) (hl : LiveX st h) (acc : List Handle) :
    Red.appArgsAccS st h acc = some (appArgsP st h ++ acc) := by
  obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hl
  cases w with
  | app f a =>
    obtain ⟨⟨hf, hf3⟩, -⟩ := kids hwf hv
    rw [Red.appArgsAccS.eq_1, hv, appArgsP_app hv (lt3 hf3)]
    simp only [lt3 hf3, ↓reduceIte]
    rw [appArgsAccS_eq hwf f hf (a :: acc), List.append_assoc, List.singleton_append]
  | _ =>
    rw [Red.appArgsAccS.eq_1, hv, appArgsP_not (by intro f a h; cases h.symm.trans hv)]
    simp
termination_by h
decreasing_by exact lt3 hf3

/-! ## `classNPcOf` -/

/-- The parameter count of an outside inductive, from what the environment finds. -/
def npcOf : Option CInfoH → Nat
  | some (.indInfo _ caps) => caps.nparams
  | _ => 0

variable {σ : Type} [IndCtx σ]

theorem npc_member {p : BlockShape} {fe : EnvV} {i : Handle} (s : σ) (hm : p.memberNames.contains i = true) :
    (classNPcOf (σ := σ) p fe i).run s = .ok (p.nP, s) := by
  simp only [classNPcOf, hm, ↓reduceIte]; rfl

theorem npc_outside {p : BlockShape} {fe : EnvV} {i : Handle} (s : σ) (hm : p.memberNames.contains i = false) :
    (classNPcOf (σ := σ) p fe i).run s = .ok (npcOf (EnvV.findV (IndCtx.store s) fe i), s) := by
  simp only [classNPcOf, hm, Bool.false_eq_true, ↓reduceIte]
  show (EnvV.find? fe i >>= _) s = _
  show (fun c => (match c with
    | some (.indInfo _ caps) => (pure caps.nparams : AM σ Nat)
    | _ => pure 0) s) (EnvV.findV (IndCtx.store s) fe i) = _
  cases EnvV.findV (IndCtx.store s) fe i with
  | none => rfl
  | some c => cases c <;> rfl

/-! ## `classReadSlot` -/

/-! ## `classReadMinor` answers only minor slots -/

/-- A computation whose `some` answers are minor slots. -/
def Minorish (m : AM σ (Option ClassSlot)) : Prop :=
  ∀ s s' sl, m.run s = .ok (some sl, s') → ∃ c cn ihs, sl = .minor c cn ihs

theorem minorish_bind {α : Type} {x : AM σ α} {f : α → AM σ (Option ClassSlot)} (hf : ∀ a, Minorish (f a)) :
    Minorish (x >>= f) := by
  intro s s' sl h
  rw [StateT.run_bind] at h
  cases hx : x.run s with
  | error e => rw [hx] at h; cases h
  | ok q => rw [hx] at h; exact hf q.1 q.2 s' sl h

theorem minorish_none : Minorish (σ := σ) (pure none) := by
  intro s s' sl h; cases h

theorem minorish_minor (c : Nat) (cn : Handle) (ihs : List (Nat × Nat)) :
    Minorish (σ := σ) (pure (some (.minor c cn ihs))) := by
  intro s s' sl h; cases h; exact ⟨c, cn, ihs, rfl⟩

theorem minorish_fail : Minorish (σ := σ) failDanglingE := by
  intro s s' sl h; cases h

theorem minorish_bind_minor {β : Type} {x : AM σ β} (c : Nat) (cn : Handle) (f : β → List (Nat × Nat)) :
    Minorish (σ := σ) (x >>= fun b => pure (some (.minor c cn (f b)))) :=
  minorish_bind fun b => minorish_minor c cn (f b)

/-! ## `classReadSlots` one binder at a time -/

/-- The motive positions after a slot. -/
def mpNext (slot : ClassSlot) (mp : List Nat) (d np : Nat) : List Nat :=
  match slot with
  | .motive _ => mp ++ [d - np]
  | .minor _ _ _ => mp

/-! ## The loop's run equation -/

end ConLecheX86.Prove.F11.Dread.SlotsModel
