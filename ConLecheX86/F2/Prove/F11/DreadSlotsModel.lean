import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.Prove.F11.DreadRecords
import ConLecheX86.M3a.RedBase
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.DreadSlotsModel

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ConLecheX86.F2.Prove.F11.Dread.SlotsModel
open_if_ns ConLecheX86.Prove.F11.Dread.SlotsModel
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread

open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11.Dread
open ConLecheX86.Prove.F11.WalkPureAux

/-! ## The motive positions -/

/-! ## The pure readings -/

/-! ## M3a's spine readers -/

/-! ## `classNPcOf` -/

variable {σ : Type} [IndCtx σ]

/-! ## `classReadSlot` -/

/-- **The minor branch**: the telescope's result is no sort. -/
theorem slot_minor {p : BlockShape} {fe : EnvV} {np : Nat} {mp : List Nat} {d : Nat} {dom : Handle} {s : σ}
    (hwf : (IndCtx.store s).WF) (hl : LiveX (IndCtx.store s) dom) (h32 : dom < 2 ^ 32) {w : NodeE}
    (hr : (IndCtx.store s).viewE? (piResP (IndCtx.store s) dom) = some w) (hns : ∀ u, w ≠ .sort u) :
    (classReadSlotF2 (σ := σ) p fe np mp d dom).run s = (classReadMinorF2 (σ := σ) np mp d dom).run s := by
  rw [classReadSlotF2, StateT.run_bind, piResult_run hwf _ dom hl (lt_fuel h32), ok_bind, StateT.run_bind,
    tagOf_run hr, ok_bind]
  cases w <;> first | rfl | exact absurd rfl (hns _)

/-- The motive branch, no binder: `none`. -/
theorem slot_nobind {p : BlockShape} {fe : EnvV} {np : Nat} {mp : List Nat} {d : Nat} {dom : Handle} {s : σ}
    (hwf : (IndCtx.store s).WF) (hl : LiveX (IndCtx.store s) dom) (h32 : dom < 2 ^ 32) {u : Handle}
    (hr : (IndCtx.store s).viewE? (piResP (IndCtx.store s) dom) = some (.sort u))
    (hnil : piTysP (IndCtx.store s) dom = []) :
    (classReadSlotF2 (σ := σ) p fe np mp d dom).run s = .ok (none, s) := by
  rw [classReadSlotF2, StateT.run_bind, piResult_run hwf _ dom hl (lt_fuel h32), ok_bind, StateT.run_bind,
    tagOf_run hr, ok_bind]
  simp only [tagE, beq_self_eq_true, ↓reduceIte]
  rw [StateT.run_bind, piBinders_run hwf _ dom hl (lt_fuel h32), ok_bind]
  dsimp only
  rw [hnil]
  rfl

/-- The motive branch, the last binder's head no constant: `none`. -/
theorem slot_nohead {p : BlockShape} {fe : EnvV} {np : Nat} {mp : List Nat} {d : Nat} {dom : Handle} {s : σ}
    (hwf : (IndCtx.store s).WF) (hl : LiveX (IndCtx.store s) dom) (h32 : dom < 2 ^ 32) {u : Handle}
    (hr : (IndCtx.store s).viewE? (piResP (IndCtx.store s) dom) = some (.sort u)) {mdom : Handle}
    (hlast : (piTysP (IndCtx.store s) dom).getLast? = some mdom) (hml : LiveX (IndCtx.store s) mdom)
    (hm32 : mdom < 2 ^ 32) {w : NodeE} (hh : (IndCtx.store s).viewE? (appFnP (IndCtx.store s) mdom) = some w)
    (hnc : ∀ a b, w ≠ .const a b) :
    (classReadSlotF2 (σ := σ) p fe np mp d dom).run s = .ok (none, s) := by
  rw [classReadSlotF2, StateT.run_bind, piResult_run hwf _ dom hl (lt_fuel h32), ok_bind, StateT.run_bind,
    tagOf_run hr, ok_bind]
  simp only [tagE, beq_self_eq_true, ↓reduceIte]
  rw [StateT.run_bind, piBinders_run hwf _ dom hl (lt_fuel h32), ok_bind]
  dsimp only
  rw [hlast]
  dsimp only
  rw [StateT.run_bind, getAppFn_run hwf _ mdom hml (lt_fuel hm32), ok_bind, StateT.run_bind, tagOf_run hh, ok_bind]
  cases w <;> first | rfl | exact absurd rfl (hnc _ _)

/-- **The motive branch**: the class of the last binder's domain, at the class's parameter count. -/
theorem slot_motive {p : BlockShape} {fe : EnvV} {np : Nat} {mp : List Nat} {d : Nat} {dom : Handle} {s : σ}
    (hwf : (IndCtx.store s).WF) (hl : LiveX (IndCtx.store s) dom) (h32 : dom < 2 ^ 32) {u : Handle}
    (hr : (IndCtx.store s).viewE? (piResP (IndCtx.store s) dom) = some (.sort u)) {mdom : Handle}
    (hlast : (piTysP (IndCtx.store s) dom).getLast? = some mdom) (hml : LiveX (IndCtx.store s) mdom)
    (hm32 : mdom < 2 ^ 32) {iName us : Handle}
    (hh : (IndCtx.store s).viewE? (appFnP (IndCtx.store s) mdom) = some (.const iName us)) {npc : Nat}
    (hn : (classNPcOf (σ := σ) p fe iName).run s = .ok (npc, s)) :
    (classReadSlotF2 (σ := σ) p fe np mp d dom).run s =
      .ok (some (.motive ⟨iName, us, (appArgsP (IndCtx.store s) mdom).take npc⟩), s) := by
  rw [classReadSlotF2, StateT.run_bind, piResult_run hwf _ dom hl (lt_fuel h32), ok_bind, StateT.run_bind,
    tagOf_run hr, ok_bind]
  simp only [tagE, beq_self_eq_true, ↓reduceIte]
  rw [StateT.run_bind, piBinders_run hwf _ dom hl (lt_fuel h32), ok_bind]
  dsimp only
  rw [hlast]
  dsimp only
  rw [StateT.run_bind, getAppFn_run hwf _ mdom hml (lt_fuel hm32), ok_bind, StateT.run_bind, tagOf_run hh, ok_bind]
  simp only [tagE, beq_self_eq_true, ↓reduceIte]
  rw [StateT.run_bind, viewConst_run hh, ok_bind]
  dsimp only
  rw [StateT.run_bind, getAppArgs_run hwf _ mdom hml (lt_fuel hm32), ok_bind, StateT.run_bind, hn, ok_bind]
  rfl

/-! ## `classReadMinor` answers only minor slots -/

/-- **`classReadMinor` answers `some` only with a minor slot.** -/
theorem minor_is_minor (nP : Nat) (mp : List Nat) (d : Nat) (dom : Handle) :
    ConLecheX86.Prove.F11.Dread.SlotsModel.Minorish (σ := σ) (classReadMinorF2 nP mp d dom) := by
  unfold classReadMinorF2
  refine ConLecheX86.Prove.F11.Dread.SlotsModel.minorish_bind fun q => ?_
  refine ConLecheX86.Prove.F11.Dread.SlotsModel.minorish_bind fun r => ?_
  rcases r with _ | ⟨fvs, concl⟩
  · exact ConLecheX86.Prove.F11.Dread.SlotsModel.minorish_none
  refine ConLecheX86.Prove.F11.Dread.SlotsModel.minorish_bind fun r => ?_
  rcases r with _ | pp
  · exact ConLecheX86.Prove.F11.Dread.SlotsModel.minorish_none
  dsimp only
  rcases classOfMotiveVar nP mp pp with _ | c
  · exact ConLecheX86.Prove.F11.Dread.SlotsModel.minorish_none
  refine ConLecheX86.Prove.F11.Dread.SlotsModel.minorish_bind fun args => ?_
  rcases args.getLast? with _ | last
  · exact ConLecheX86.Prove.F11.Dread.SlotsModel.minorish_none
  refine ConLecheX86.Prove.F11.Dread.SlotsModel.minorish_bind fun hd => ?_
  refine ConLecheX86.Prove.F11.Dread.SlotsModel.minorish_bind fun tg => ?_
  split
  · refine ConLecheX86.Prove.F11.Dread.SlotsModel.minorish_bind fun r => ?_
    rcases r with _ | ⟨cn, _⟩
    · exact ConLecheX86.Prove.F11.Dread.SlotsModel.minorish_fail
    · exact ConLecheX86.Prove.F11.Dread.SlotsModel.minorish_bind_minor c cn id
  · exact ConLecheX86.Prove.F11.Dread.SlotsModel.minorish_none

/-! ## `classReadSlots` one binder at a time -/

/-- At a residual that is no `∀`: `none`. -/
theorem slots_notpi {p : BlockShape} {fe : EnvV} {np m : Nat} {mp : List Nat} {d : Nat} {e : Handle} {s : σ}
    {w : NodeE} (hv : (IndCtx.store s).viewE? e = some w) (hne : ∀ a b, w ≠ .forallE a b) :
    (classReadSlotsF2 (σ := σ) p fe np (m + 1) mp d e).run s = .ok (none, s) := by
  rw [classReadSlotsF2, StateT.run_bind, tagOf_run hv, ok_bind]
  cases w <;> first | rfl | exact absurd rfl (hne _ _)

/-- A binder whose domain reads as `none`: `none`. -/
theorem slots_slot_none {p : BlockShape} {fe : EnvV} {np m : Nat} {mp : List Nat} {d : Nat} {e dom body : Handle}
    {s s1 : σ} (hv : (IndCtx.store s).viewE? e = some (.forallE dom body))
    (h1 : (classReadSlotF2 (σ := σ) p fe np mp d dom).run s = .ok (none, s1)) :
    (classReadSlotsF2 (σ := σ) p fe np (m + 1) mp d e).run s = .ok (none, s1) := by
  rw [classReadSlotsF2, StateT.run_bind, tagOf_run hv, ok_bind]
  simp only [tagE, beq_self_eq_true, ↓reduceIte]
  rw [StateT.run_bind, viewBind_run_pi hv, ok_bind]
  dsimp only
  rw [StateT.run_bind, h1, ok_bind]
  rfl

/-- **One binder**: its slot, its free variable, the body opened, the rest. -/
theorem slots_step {p : BlockShape} {fe : EnvV} {np m : Nat} {mp : List Nat} {d : Nat} {e dom body : Handle}
    {s s1 s2 s3 s' : σ} {slot : ClassSlot} {fv b2 : Handle} {r : Option (List ClassSlot)}
    (hv : (IndCtx.store s).viewE? e = some (.forallE dom body))
    (h1 : (classReadSlotF2 (σ := σ) p fe np mp d dom).run s = .ok (some slot, s1))
    (h2 : (internFVarEF2 (σ := σ) d dom).run s1 = .ok (fv, s2))
    (h3 : (instantiate1FastF2 (σ := σ) coreWalkFuel body fv 0).run s2 = .ok (b2, s3))
    (h4 : (classReadSlotsF2 (σ := σ) p fe np m (ConLecheX86.Prove.F11.Dread.SlotsModel.mpNext slot mp d np) (d + 1) b2).run s3 = .ok (r, s')) :
    (classReadSlotsF2 (σ := σ) p fe np (m + 1) mp d e).run s = .ok (r.map (slot :: ·), s') := by
  rw [classReadSlotsF2, StateT.run_bind, tagOf_run hv, ok_bind]
  simp only [tagE, beq_self_eq_true, ↓reduceIte]
  rw [StateT.run_bind, viewBind_run_pi hv, ok_bind]
  dsimp only
  rw [StateT.run_bind, h1, ok_bind]
  dsimp only
  cases slot with
  | motive k =>
    simp only [ConLecheX86.Prove.F11.Dread.SlotsModel.mpNext] at h4
    rw [StateT.run_bind, h2, ok_bind, StateT.run_bind, h3, ok_bind]
    dsimp only
    rw [StateT.run_bind, h4, ok_bind]
    cases r <;> rfl
  | minor c cn ihs =>
    simp only [ConLecheX86.Prove.F11.Dread.SlotsModel.mpNext] at h4
    rw [StateT.run_bind, h2, ok_bind, StateT.run_bind, h3, ok_bind]
    dsimp only
    rw [StateT.run_bind, h4, ok_bind]
    cases r <;> rfl

/-! ## The loop's run equation -/

def Inv (p : BlockShape) (fe : EnvV) (np n : Nat) (e0 : Handle) (s0 : σ) (j : Nat) (sls : List ClassSlot)
    (e : Handle) (s : σ) : Prop :=
  ∀ r s', (classReadSlotsF2 (σ := σ) p fe np (n - j) (motPosOf sls) (np + j) e).run s = .ok (r, s') →
    (classReadSlotsF2 (σ := σ) p fe np n [] np e0).run s0 = .ok (r.map (sls ++ ·), s')

theorem inv_zero (p : BlockShape) (fe : EnvV) (np n : Nat) (e0 : Handle) (s0 : σ) :
    Inv p fe np n e0 s0 0 [] e0 s0 := by
  intro r s' h
  rw [Nat.sub_zero, Nat.add_zero, ConLecheX86.Prove.F11.Dread.SlotsModel.motPosOf_nil] at h
  rw [h]
  cases r <;> rfl

/-- **One slot further.** -/
theorem inv_step {p : BlockShape} {fe : EnvV} {np n : Nat} {e0 : Handle} {s0 : σ} {j : Nat} {sls : List ClassSlot}
    {e dom body : Handle} {s s1 s2 s3 : σ} {slot : ClassSlot} {fv b2 : Handle}
    (hinv : Inv p fe np n e0 s0 j sls e s) (hj : j < n) (hlen : sls.length = j)
    (hv : (IndCtx.store s).viewE? e = some (.forallE dom body))
    (h1 : (classReadSlotF2 (σ := σ) p fe np (motPosOf sls) (np + j) dom).run s = .ok (some slot, s1))
    (h2 : (internFVarEF2 (σ := σ) (np + j) dom).run s1 = .ok (fv, s2))
    (h3 : (instantiate1FastF2 (σ := σ) coreWalkFuel body fv 0).run s2 = .ok (b2, s3)) :
    Inv p fe np n e0 s0 (j + 1) (sls ++ [slot]) b2 s3 := by
  intro r s' h
  have hmp : ConLecheX86.Prove.F11.Dread.SlotsModel.mpNext slot (motPosOf sls) (np + j) np = motPosOf (sls ++ [slot]) := by
    cases slot with
    | motive k => simp only [ConLecheX86.Prove.F11.Dread.SlotsModel.mpNext, ConLecheX86.Prove.F11.Dread.SlotsModel.motPosOf_snoc_motive, hlen, Nat.add_sub_cancel_left]
    | minor c cn ihs => simp only [ConLecheX86.Prove.F11.Dread.SlotsModel.mpNext, ConLecheX86.Prove.F11.Dread.SlotsModel.motPosOf_snoc_minor]
  rw [← hmp, show n - (j + 1) = n - j - 1 by omega, show np + (j + 1) = np + j + 1 by omega] at h
  have hs := slots_step (m := n - j - 1) hv h1 h2 h3 h
  rw [show n - j - 1 + 1 = n - j by omega] at hs
  rw [hinv _ _ hs]
  cases r <;> simp

/-- **At the end**: the whole run's answer is the slots made. -/
theorem inv_done {p : BlockShape} {fe : EnvV} {np n : Nat} {e0 : Handle} {s0 : σ} {sls : List ClassSlot}
    {e : Handle} {s : σ} (hinv : Inv p fe np n e0 s0 n sls e s) :
    (classReadSlotsF2 (σ := σ) p fe np n [] np e0).run s0 = .ok (some sls, s) := by
  have := hinv (some []) s (by rw [Nat.sub_self]; rfl)
  rw [this]; simp

theorem inv_none {p : BlockShape} {fe : EnvV} {np n : Nat} {e0 : Handle} {s0 : σ} {j : Nat}
    {sls : List ClassSlot} {e : Handle} {s s' : σ} (hinv : Inv p fe np n e0 s0 j sls e s)
    (h : (classReadSlotsF2 (σ := σ) p fe np (n - j) (motPosOf sls) (np + j) e).run s = .ok (none, s')) :
    (classReadSlotsF2 (σ := σ) p fe np n [] np e0).run s0 = .ok (none, s') :=
  hinv none s' h

/-- At a residual that is no `∀`, a binder left: `none`. -/
theorem inv_notpi {p : BlockShape} {fe : EnvV} {np n : Nat} {e0 : Handle} {s0 : σ} {j : Nat}
    {sls : List ClassSlot} {e : Handle} {s : σ} (hinv : Inv p fe np n e0 s0 j sls e s) (hj : j < n) {w : NodeE}
    (hv : (IndCtx.store s).viewE? e = some w) (hne : ∀ a b, w ≠ .forallE a b) :
    (classReadSlotsF2 (σ := σ) p fe np n [] np e0).run s0 = .ok (none, s) := by
  refine inv_none hinv ?_
  rw [show n - j = (n - j - 1) + 1 by omega]
  exact slots_notpi hv hne

/-- At a binder whose domain reads as `none`. -/
theorem inv_slot_none {p : BlockShape} {fe : EnvV} {np n : Nat} {e0 : Handle} {s0 : σ} {j : Nat}
    {sls : List ClassSlot} {e dom body : Handle} {s s1 : σ} (hinv : Inv p fe np n e0 s0 j sls e s) (hj : j < n)
    (hv : (IndCtx.store s).viewE? e = some (.forallE dom body))
    (h1 : (classReadSlotF2 (σ := σ) p fe np (motPosOf sls) (np + j) dom).run s = .ok (none, s1)) :
    (classReadSlotsF2 (σ := σ) p fe np n [] np e0).run s0 = .ok (none, s1) := by
  refine inv_none hinv ?_
  rw [show n - j = (n - j - 1) + 1 by omega]
  exact slots_slot_none hv h1

end ConLecheX86.F2.Prove.F11.Dread.SlotsModel
