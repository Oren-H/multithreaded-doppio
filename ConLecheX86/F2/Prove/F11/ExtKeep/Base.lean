import ConLecheX86.Prove.F11.EnvKeepRead
import ConLecheX86.Prove.F11.ExtKeep.Base
import ConLecheX86.F2.Prove.F11.EnvKeepRead
import ConLecheX86.F2.Roots.R02Intern
import ConLecheX86.F2.Roots.ExtKeepIntern
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.OpenRun

open Kraken.X64

set_option autoImplicit false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Link.Rerun

namespace ConLecheX86.F2.Prove.F11.ExtKeep
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.ExtKeep

/-! ## The store walks `inst1WF2` and `instListWF2` (`EnvKeepRead`'s, at `ExtTop`) -/

theorem ws_internX {s : WS} {v : NodeE} {r : Handle} {s' : WS} (h : s.internF2 v = some (r, s')) :
    ExtTop s.st s'.st := by
  unfold WS.internF2 at h
  split at h
  · rename_i h1 st1 hi
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact intern_extTop (v := .e _) hi
  · cases h

theorem ws_rebuildX {s : WS} {h : Handle} {o n : NodeE} {r : Handle} {s' : WS}
    (hr : s.rebuildF2 h o n = some (r, s')) : ExtTop s.st s'.st := by
  unfold WS.rebuildF2 at hr
  split at hr
  · simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨-, rfl⟩ := hr
    exact ExtTop.refl _
  · exact ws_internX hr

theorem inst1Go_ext (v : Handle) : ∀ (h d : Nat) (s : WS) (r : Handle) (s' : WS),
    inst1GoF2 v h d s = some (r, s') → ExtTop s.st s'.st := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
  intro d s r s' hg
  rw [inst1GoF2] at hg
  repeat' split at hg
  all_goals
    fwd [ih _ (by assumption) _ _ _ _, ws_rebuildX, ws_internX]
  all_goals wcloseX hg

theorem inst1W_ext {st st' : Store} {e v r : Handle} {d : Nat} (hg : inst1WF2 st e v d = some (r, st')) :
    ExtTop st st' := by
  unfold inst1WF2 at hg
  split at hg
  · rename_i r1 s1 h1
    have := inst1Go_ext v e d { st := st } r1 s1 h1
    simp only [Option.some.injEq, Prod.mk.injEq] at hg
    obtain ⟨-, rfl⟩ := hg
    exact this
  · cases hg

theorem instListEnter_ofX {u : MemoPolicy} {args : Array Handle} {k c : Nat}
    (hgo : ∀ (d : Nat) (s : WS) (r : Handle) (s' : WS), instListGoF2 u args k c d s = some (r, s') →
      ExtTop s.st s'.st)
    {d : Nat} {s : WS} {r : Handle} {s' : WS} (he : instListEnterF2 u args k c d s = some (r, s')) :
    ExtTop s.st s'.st := by
  rw [instListEnterF2] at he
  split at he
  · wcloseX he
  · exact hgo _ _ _ _ he

theorem instListGo_ext (u : MemoPolicy) (args : Array Handle) :
    ∀ (k h d : Nat) (s : WS) (r : Handle) (s' : WS),
      instListGoF2 u args k h d s = some (r, s') → ExtTop s.st s'.st := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
  intro h
  induction h using Nat.strongRecOn with
  | ind h ihh =>
  intro d s r s' hg
  rw [instListGoF2] at hg
  simp only [] at hg
  repeat' split at hg
  all_goals
    fwd [ihk _ (by assumption) _ _ _ _ _, ws_internX,
      ws_withMemoX (fun _ _ hk => by
        repeat' split at hk
        all_goals fwd [instListEnter_ofX (ihh _ (by assumption)), ws_internX]
        all_goals wcloseX hk)]
  all_goals wcloseX hg

theorem instListW_ext {u : MemoPolicy} {st st' : Store} {e r : Handle} {args : Array Handle}
    {d : Nat} (hg : instListWF2 u st e args d = some (r, st')) : ExtTop st st' := by
  unfold instListWF2 at hg
  repeat' split at hg
  all_goals fwd [instListGo_ext u args _ _ _ _ _ _]
  all_goals wcloseX hg

namespace Knot
open ConLecheX86.Prove.F11.ExtKeep.Knot

theorem kExtKeep_putUM (L : Lim2) (fe : EnvV) (e : Bool) (sl : Slot) (k v : Handle) :
    KExtKeep (putUMF2 L fe e sl k v) := by
  unfold putUMF2
  refine kExtKeep_bind (kExtKeep_freshH fe k) (fun _ => ?_)
  exact kExtKeep_modify (fun s => extTop_of_eq
    (ConLecheX86.F2.Prove.F11.EnvKeepRead.Knot.store_putU _ _ _ _ _ _ _))

/-- **What extends the store under an opened binder extends it.** -/
theorem kExtKeep_withOpenF2 {α : Type} {d : Nat} {T : Handle} {body : Handle → RM α} {first : Bool} (hb : ∀ v, KExtKeep (body v)) :
    KExtKeep (withOpenF2 d T body first) := fun s s' r h => by
  obtain ⟨-, -, v, st, s₁, hi, -, hr, rfl⟩ := ConLecheX86.F2.Prove.F11.OpenRun.withOpen_run h
  have h1 := hi (fun a b => ExtTop a b) (fun _ => ExtTop.refl _) (fun _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ _ h => intern_extTop h)
  exact h1.ctx (hb v _ s₁ r hr)

/-- A nest closed: nodes are interned, nothing else. -/
theorem kExtKeep_closeHF2 (d : Nat) (vs : List Handle) (e : Handle) (c : Nat) : KExtKeep (closeHF2 d vs e c) := fun s s' r h => by
  obtain ⟨st, h1, rfl⟩ := OpenRun.runW_ok h
  exact ConLecheX86.F2.Prove.F11.OpenRun.closeW_interned h1 (fun a b => ExtTop a b) (fun _ => ExtTop.refl _) (fun _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ _ h => intern_extTop h)

theorem kExtKeep_storeChainFH (L : Lim2) (fe : EnvV) (e c : Bool) (pend pendC : List Handle) (v : Handle) :
    KExtKeep (storeChainFHF2 L fe e c pend pendC v) := by
  unfold storeChainFHF2
  split
  · exact kExtKeep_pure _
  · exact kExtKeep_forM (fun k => kExtKeep_putUM L fe e .whnfCore k v) pend

theorem kExtKeep_memoU (L : Lim2) (fe : EnvV) (e : Bool) (sl : Slot) {body : Nat → Handle → RM Handle}
    (hb : ∀ d i, KExtKeep (body d i)) (d : Nat) (i : Handle) :
    KExtKeep (memoUF2 L fe e sl body d i) := by
  unfold memoUF2
  split
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_probeU fe e sl i)) (fun o => ?_)
    split
    · exact kExtKeep_pure _
    · refine kExtKeep_bind (hb d i) (fun r => ?_)
      exact kExtKeep_bind (kExtKeep_putUM L fe e sl i r) (fun _ => kExtKeep_pure _)
  · exact hb d i

theorem kExtKeep_memoW (L : Lim2) (fe : EnvV) (e : Bool) {body : Nat → Handle → RM Handle} (hb : ∀ d i, KExtKeep (body d i)) (d : Nat) (i : Handle) :
    KExtKeep (memoWF2 L fe e body d i) := by
  unfold memoWF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_probeU fe e .whnf i)) (fun o => ?_)
  split
  · exact kExtKeep_pure _
  · refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => kExtKeep_bind (hb d i) (fun r => ?_))
    refine kExtKeep_bind ?_ (fun _ => kExtKeep_pure _)
    unfold putWMF2
    refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => ?_)
    split
    · exact kExtKeep_putUM L fe e .whnf i r
    · exact kExtKeep_modify (fun s => extTop_of_eq (ConLecheX86.Link.RState.xPutW_store ..))

/-! ## The knot: the level recursion, with the five bodies as its only obligation -/

/-- **The knot extends the store, at every level and in both towers, given its bodies.** -/
theorem knotH_keepsX (L : Lim2) (fe : EnvV) {B : Bodies} (hB : BodiesKeepX B) :
    ∀ (f : Nat) (e : Bool), KnotKeepsX (knotHF2 L fe B f e)
  | 0, _ => knotKeepsX_exhausted
  | f + 1, e => by
    refine ⟨fun c d i => hB.whnfCore e _ (knotH_keepsX L fe hB f e) c d i, fun d i => ?_,
      fun d i => kExtKeep_memoU L fe e .infer
        (fun d i => hB.infer e _ (knotH_keepsX L fe hB f e) d i) d i,
      fun d i => kExtKeep_memoU L fe e .inferIO
        (fun d i => hB.inferIO e _ (knotH_keepsX L fe hB f e) d i) d i,
      fun d a b => kExtKeep_memoB fe e
        (fun d a b => hB.defeq e _ (knotH_keepsX L fe hB f e) d a b) d a b,
      fun d a b => kExtKeep_memoB fe true
        (fun d a b => hB.defeq true _ (knotH_keepsX L fe hB f true) d a b) d a b⟩
    refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => ?_)
    split
    · exact kExtKeep_pure _
    · exact kExtKeep_memoW L fe e (fun d i => hB.whnf e _ (knotH_keepsX L fe hB f e) d i) d i

end Knot

end ConLecheX86.F2.Prove.F11.ExtKeep
