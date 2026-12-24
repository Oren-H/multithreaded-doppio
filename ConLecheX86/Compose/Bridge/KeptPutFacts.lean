import ConLecheX86.Prove.Kept.PutView
import ConLecheX86.Prove.Kept.ModelRel
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F7.HeadLam

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Prove.F7

namespace ConLecheX86.Compose.Bridge.Kept

/-! ## 1. The cache-word writes keep the store image -/

/-- An expression node takes at least three words. -/
theorem three_le_words_e (n : NodeE) : 3 ≤ (Node.e n).words := by
  cases n
  all_goals first
    | exact Nat.le_refl 3
    | exact Nat.le_succ 3
    | (show 3 ≤ (if _ < 2 ^ 64 then 3 else 5 + limbs _); split <;> lia)

/-! ## 2. The memo liveness after a write -/

/-- Every hit of a unary probe of `σ` is a live expression handle of `σ.store`. -/
def LiveU (σ : RState) : Prop :=
  ∀ (e : Bool) (sl : Slot) (k v : Handle), σ.getU e sl k = some v → LiveE σ.store v

theorem liveU_store {σ : RState} (hl : LiveU σ) {st : Store} (hx : σ.store.Ext st) :
    LiveU { σ with store := st } :=
  fun e sl k v hg => LiveE.ext hx (hl e sl k v hg)

/-- A step that changes the pairs' table alone keeps every stored answer live. -/
theorem liveU_pairOnly {σ σ' : RState} (hl : LiveU σ) (h : ConLecheX86.Link.PairOnly σ σ') : LiveU σ' := by
  rw [h]
  exact fun e' sl k' v hg => hl e' sl k' v hg

theorem liveU_putBRaw {σ : RState} (hl : LiveU σ) (e : Bool) (k : Handle × Handle) (r : Bool) :
    LiveU (σ.putBRaw e k r) := liveU_pairOnly hl (ConLecheX86.Link.RState.putWay_only _ _ _ _ _)

theorem liveU_putPRaw {σ : RState} (hl : LiveU σ) (e : Bool) (k : Handle × Handle) (r : Bool) :
    LiveU (σ.putPRaw e k r) := liveU_pairOnly hl (ConLecheX86.Link.RState.putWay_only _ _ _ _ _)

/-- The defeq put writes the pair table only, whichever entry it makes. -/
theorem liveU_putB {σ : RState} (hl : LiveU σ) (fe : EnvV) (e : Bool) (a b : Handle) (r : Bool) :
    LiveU (σ.putB fe e a b r) := by
  rw [M.putB_def]
  split
  · exact liveU_putBRaw hl e (a, b) r
  · split
    · exact liveU_putPRaw hl e (a, b) r
    · exact hl

/-! ## The memo liveness with what is kept at an application -/

/-- Every hit of a unary probe is live, and what is kept at an application is a lambda's node (`HeadLam`). -/
def Live' (σ : RState) : Prop := LiveU σ ∧ HeadLam σ

theorem live'_store {σ : RState} (hl : Live' σ) {st : Store} (hx : σ.store.Ext st) : Live' { σ with store := st } :=
  ⟨liveU_store hl.1 hx, hl.2.mono (fun _ _ h => h) hx⟩

/-- A step that changes the pairs' table alone keeps what is kept at an application. -/
theorem headLam_pairOnly {σ σ' : RState} (hl : HeadLam σ) (h : ConLecheX86.Link.PairOnly σ σ') : HeadLam σ' :=
  hl.mono (fun p q hg => by rw [h.getW] at hg; exact hg) (by rw [h.store]; exact Store.Ext.refl _)

/-- The defeq put writes the pair table only. -/
theorem live'_putB {σ : RState} (hl : Live' σ) (fe : EnvV) (e : Bool) (a b : Handle) (r : Bool) : Live' (σ.putB fe e a b r) := by
  refine ⟨liveU_putB hl.1 fe e a b r, ?_⟩
  rw [M.putB_def]
  split
  · exact headLam_pairOnly hl.2 (ConLecheX86.Link.RState.putWay_only _ _ _ _ _)
  · split
    · exact headLam_pairOnly hl.2 (ConLecheX86.Link.RState.putWay_only _ _ _ _ _)
    · exact hl.2

end ConLecheX86.Compose.Bridge.Kept
