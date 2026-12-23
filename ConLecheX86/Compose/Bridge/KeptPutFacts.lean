import ConLecheX86.Prove.Kept.PutView
import ConLecheX86.Prove.Kept.ModelRel
import ConLecheX86.Prove.F7.KFacts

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
    | (show 3 ≤ (if _ < 2 ^ 64 then 3 else 5 + limbs _); split <;> omega)

/-! ## 2. The memo liveness after a write -/

/-- Every hit of a unary probe of `σ` is a live expression handle of `σ.store`. -/
def Live' (σ : RState) : Prop :=
  ∀ (e : Bool) (sl : Slot) (k v : Handle), σ.getU e sl k = some v → LiveE σ.store v

/-- Every slot of the X-record `x` that holds a handle holds a live expression handle of `st`. -/
def XLive (st : Store) (x : XRec) : Prop :=
  (∀ w, x.whnfP = some w → LiveE st w) ∧ (∀ w, x.inferIOP = some w → LiveE st w) ∧
    (∀ w, x.whnfCoreE = some w → LiveE st w) ∧ (∀ w, x.whnfE = some w → LiveE st w) ∧
    (∀ w, x.inferE = some w → LiveE st w) ∧ (∀ w, x.inferIOE = some w → LiveE st w)

theorem xLive_empty (st : Store) : XLive st {} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro w hw <;> cases hw

theorem live'_of_parts {σ : RState}
    (h1 : ∀ (k w : Handle), σ.t1.get? k = some w → LiveE σ.store w)
    (h2 : ∀ (k w : Handle), σ.t2.get? k = some w → LiveE σ.store w)
    (hx : ∀ (k : Handle) (x : XRec), σ.xrec[k]? = some x → XLive σ.store x) : Live' σ := by
  intro e sl k w hg
  cases e <;> cases sl
  · exact h2 k w hg
  · exact nomatch hg
  · obtain ⟨x, hx', hw⟩ := Option.bind_eq_some_iff.mp hg
    exact (hx k x hx').1 w hw
  · exact h1 k w hg
  · obtain ⟨x, hx', hw⟩ := Option.bind_eq_some_iff.mp hg
    exact (hx k x hx').2.1 w hw
  · obtain ⟨x, hx', hw⟩ := Option.bind_eq_some_iff.mp hg
    exact (hx k x hx').2.2.1 w hw
  · exact nomatch hg
  · obtain ⟨x, hx', hw⟩ := Option.bind_eq_some_iff.mp hg
    exact (hx k x hx').2.2.2.1 w hw
  · obtain ⟨x, hx', hw⟩ := Option.bind_eq_some_iff.mp hg
    exact (hx k x hx').2.2.2.2.1 w hw
  · obtain ⟨x, hx', hw⟩ := Option.bind_eq_some_iff.mp hg
    exact (hx k x hx').2.2.2.2.2 w hw

theorem Live'.t1 {σ : RState} (hl : Live' σ) : ∀ (k w : Handle), σ.t1.get? k = some w → LiveE σ.store w :=
  fun k w hg => hl false .infer k w hg

theorem Live'.t2 {σ : RState} (hl : Live' σ) : ∀ (k w : Handle), σ.t2.get? k = some w → LiveE σ.store w :=
  fun k w hg => hl false .whnfCore k w hg

theorem Live'.xrec {σ : RState} (hl : Live' σ) : ∀ (k : Handle) (x : XRec), σ.xrec[k]? = some x → XLive σ.store x := by
  intro k x hx
  refine ⟨fun w hw => hl false .whnf k w ?_, fun w hw => hl false .inferIO k w ?_,
    fun w hw => hl true .whnfCore k w ?_, fun w hw => hl true .whnf k w ?_,
    fun w hw => hl true .infer k w ?_, fun w hw => hl true .inferIO k w ?_⟩
  · show σ.xrec[k]?.bind (·.whnfP) = some w
    rw [hx]; exact hw
  · show σ.xrec[k]?.bind (·.inferIOP) = some w
    rw [hx]; exact hw
  · show σ.xrec[k]?.bind (·.whnfCoreE) = some w
    rw [hx]; exact hw
  · show σ.xrec[k]?.bind (·.whnfE) = some w
    rw [hx]; exact hw
  · show σ.xrec[k]?.bind (·.inferE) = some w
    rw [hx]; exact hw
  · show σ.xrec[k]?.bind (·.inferIOE) = some w
    rw [hx]; exact hw

theorem live'_xPut {σ : RState} (hl : Live' σ) (k : Handle) {f : XRec → XRec}
    (hf : ∀ x, XLive σ.store x → XLive σ.store (f x)) : Live' (σ.xPut k f) := by
  have hins : ∀ y, XLive σ.store y → Live' { σ with xrec := σ.xrec.insert k y } := by
    intro y hy
    refine live'_of_parts (fun k w hg => hl.t1 k w hg) (fun k w hg => hl.t2 k w hg) ?_
    intro k' x' hk'
    show XLive σ.store x'
    rw [Std.HashMap.getElem?_insert] at hk'
    split at hk'
    · cases hk'; exact hy
    · exact hl.xrec k' x' hk'
  cases hx : σ.xrec[k]? with
  | some x => rw [M.xPut_some hx]; exact hins _ (hf x (hl.xrec k x hx))
  | none =>
    rw [M.xPut_none hx]
    split
    · exact hins _ (hf _ (xLive_empty _))
    · exact hl

theorem live'_putURaw {σ : RState} (hl : Live' σ) {v : Handle} (hv : LiveE σ.store v) (e : Bool) (sl : Slot)
    (h : Handle) : Live' (σ.putURaw e sl h v) := by
  cases e <;> cases sl
  · rw [M.putURaw_ff_whnfCore]
    refine live'_of_parts (fun k w hg => hl.t1 k w hg) ?_ (fun k x hx => hl.xrec k x hx)
    intro k w hg
    show LiveE σ.store w
    change (σ.t2.put h v).get? k = some w at hg
    rcases Memo.get?_put hg with ⟨-, rfl⟩ | hold
    · exact hv
    · exact hl.t2 k w hold
  · exact hl
  · rw [M.putURaw_ff_whnf]
    exact live'_xPut hl h fun x hx =>
      ⟨fun w hw => by cases hw; exact hv, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2⟩
  · rw [M.putURaw_ff_infer]
    refine live'_of_parts ?_ (fun k w hg => hl.t2 k w hg) (fun k x hx => hl.xrec k x hx)
    intro k w hg
    show LiveE σ.store w
    change (σ.t1.put h v).get? k = some w at hg
    rcases Memo.get?_put hg with ⟨-, rfl⟩ | hold
    · exact hv
    · exact hl.t1 k w hold
  · rw [M.putURaw_ff_inferIO]
    exact live'_xPut hl h fun x hx =>
      ⟨hx.1, fun w hw => by cases hw; exact hv, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2⟩
  · rw [M.putURaw_tt_whnfCore]
    exact live'_xPut hl h fun x hx =>
      ⟨hx.1, hx.2.1, fun w hw => by cases hw; exact hv, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2⟩
  · exact hl
  · rw [M.putURaw_tt_whnf]
    exact live'_xPut hl h fun x hx =>
      ⟨hx.1, hx.2.1, hx.2.2.1, fun w hw => by cases hw; exact hv, hx.2.2.2.2.1, hx.2.2.2.2.2⟩
  · exact live'_xPut hl h fun x hx =>
      ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, fun w hw => by cases hw; exact hv, hx.2.2.2.2.2⟩
  · exact live'_xPut hl h fun x hx =>
      ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, fun w hw => by cases hw; exact hv⟩

theorem live'_store {σ : RState} (hl : Live' σ) {st : Store} (hx : σ.store.Ext st) :
    Live' { σ with store := st } :=
  fun e sl k v hg => LiveE.ext hx (hl e sl k v hg)

theorem live'_putBRaw {σ : RState} (hl : Live' σ) (e : Bool) (k : Handle × Handle) (r : Bool) :
    Live' (σ.putBRaw e k r) := by
  rw [M.putBRaw_def]
  exact fun e' sl k' v hg => hl e' sl k' v hg

theorem live'_putPRaw {σ : RState} (hl : Live' σ) (e : Bool) (k : Handle × Handle) (r : Bool) :
    Live' (σ.putPRaw e k r) := by
  rw [M.putPRaw_def]
  exact fun e' sl k' v hg => hl e' sl k' v hg

/-- The defeq put writes the pair table only, whichever entry it makes. -/
theorem live'_putB {σ : RState} (hl : Live' σ) (fe : EnvV) (e : Bool) (a b : Handle) (r : Bool) :
    Live' (σ.putB fe e a b r) := by
  rw [M.putB_def]
  split
  · exact live'_putBRaw hl e (a, b) r
  · split
    · exact live'_putPRaw hl e (a, b) r
    · exact hl

end ConLecheX86.Compose.Bridge.Kept
