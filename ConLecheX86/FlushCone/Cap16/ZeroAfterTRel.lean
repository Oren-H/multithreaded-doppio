import ConLecheX86.FlushCone.Cap16.ZeroAfterView

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Decl (DeclImg)
open ConLecheX86.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws)
open ConLecheX86.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Compose.OuterCap (theOuterCM)
open ConLecheX86.Cap16.BvarSweep (BvarView)
open ConLecheX86.Prove.Cap16 (RehashView cutTo)

namespace ConLecheX86.Prove.Cap16.ZeroAfterTRel

open ConLecheX86.Prove.Kept (IsE T12Rel lo32 hi32 dec32)
open ConLecheX86.Prove.View (IsConstN IsLevelN T89Rel T11Rel)
open ConLecheX86.Prove.Cap16.PartZero (M3W M3Pure)
open ConLecheX86.Prove.F9.FlushInst (TiledW capViewCM theFlushCM)
open ConLecheX86.Prove.Cap16.PartStep (ICM)
open ConLecheX86.Prove.Cap16.DataCM (dataCM)
open ConLecheX86.Prove.Cap16.PartZeroCM (szOf gzOf)
open ConLecheX86.Prove.Cap16.ZeroAfter (WStore)

/-! ## Small facts -/

theorem dec32_zero : dec32 0 = none := by simp [dec32]

theorem dec32_none {x : Nat} (h : dec32 x = none) : x = 0 := by
  unfold dec32 at h
  split at h
  · assumption
  · cases h

theorem dec32_some {x v : Nat} (h : dec32 x = some v) : x ≠ 0 ∧ v = x := by
  unfold dec32 at h
  split at h
  · cases h
  · exact ⟨‹_›, (Option.some.inj h).symm⟩

/-- The kept rows of a memo at one key. -/
theorem keep_get {V : Type} (t : Memo Handle V) (p : Handle → V → Bool) (k : Handle) :
    (t.keep p).get? k = (t.get? k).filter (p k) := by
  simp only [Memo.keep, Memo.get?, Std.HashMap.getElem?_filter']

theorem ent_of_node {st : Store} {h : Nat} {v : Node} (hn : st.node? h = some v) :
    ∃ ent, st.nodes[h]? = some ent ∧ ent.node = v := by
  unfold Store.node? at hn
  cases hent : st.nodes[h]? with
  | none => simp [hent] at hn
  | some ent => simp [hent] at hn; exact ⟨ent, rfl, hn⟩

theorem words_e (n : NodeE) : 3 ≤ (Node.e n).words := by
  cases n
  all_goals first
    | exact Nat.le_refl 3
    | exact Nat.le_succ 3
    | (show 3 ≤ (if _ < 2 ^ 64 then 3 else 5 + limbs _); split <;> omega)

/-- A live expression node is a node. -/
theorem node_of_liveE {st : Store} {v : Nat} (h : ConLecheX86.Prove.F7.LiveE st v) :
    (st.node? v).isSome := by
  unfold ConLecheX86.Prove.F7.LiveE Store.viewE? at h
  cases hn : st.node? v with
  | none => rw [hn] at h; simp at h
  | some _ => rfl

/-- A decoded level is a node. -/
theorem node_of_decodeL {st : Store} {v : Nat} (h : ∃ l, st.decodeL v = some l) :
    (st.node? v).isSome := by
  obtain ⟨l, h⟩ := h
  cases hv : st.viewL? v with
  | none => rw [Store.decodeL.eq_def, hv] at h; cases h
  | some _ =>
    unfold Store.viewL? at hv
    cases hn : st.node? v with
    | none => rw [hn] at hv; simp at hv
    | some _ => rfl

/-- No node in `[P, sb)`: a node's handle is below `P` or at least `sb`. -/
theorem live_split {st : Store} {P sb v : Nat}
    (hz : ∀ h : Nat, P ≤ h → h < sb → st.nodes[h]? = none) (hv : (st.node? v).isSome) :
    v < P ∨ sb ≤ v := by
  by_cases h1 : v < P
  · exact Or.inl h1
  · by_cases h2 : sb ≤ v
    · exact Or.inr h2
    · have hn := hz v (by omega) (by omega)
      simp [Store.node?, hn] at hv

/-! ## One memo row against one forced half -/

theorem isE_congr (st st' : Store) (h : Nat) (e : st.node? h = st'.node? h) : IsE st h ↔ IsE st' h := by
  unfold IsE; rw [e]

theorem isConst_congr (st st' : Store) (h : Nat) (e : st.node? h = st'.node? h) :
    IsConstN st h ↔ IsConstN st' h := by
  unfold IsConstN; rw [e]

theorem isLevel_congr (st st' : Store) (h : Nat) (e : st.node? h = st'.node? h) :
    IsLevelN st h ↔ IsLevelN st' h := by
  unfold IsLevelN; rw [e]

/-! ## The three relations after the step, at the model's states -/

/-! ## At the instance -/

section
variable [XHost] (M : LMap) (F11 Front : Outer) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLaws rd room cap preB)
  (W : BvarView (ICM M F11 Front Lw L))
  {RV : RehashView (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L) W}
  {promote : St → DG (theOuterCM F11 Front M Lw) → St → DG (theOuterCM F11 Front M Lw) → Prop}
  (scan : BitVec 64 → BitVec 64 → St → DG (theOuterCM F11 Front M Lw) → Nat)

end

end ConLecheX86.Prove.Cap16.ZeroAfterTRel
