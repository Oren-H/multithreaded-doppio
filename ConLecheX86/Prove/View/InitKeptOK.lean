import ConLecheX86.Prove.Kept.ModelInit
import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.View.InitWhole

open Kraken.X64

open ConLecheX86.Model X86WP.Heap ConLecheX86.Prove.Store ConLecheX86.Prove.Kept

namespace ConLecheX86.Prove.View

/-! ## The three clamped sizes -/

theorem sideLogOf_bounds (n : Nat) : 10 ≤ sideLogOf n ∧ sideLogOf n ≤ 24 := by
  unfold sideLogOf; lia

/-! ## The shape records at a zeroed image -/

/-- No slot of a zeroed X-map is occupied, so it has no occupied slot to count. -/
theorem occ_of_zero {t : XImg} (hz : ∀ i, t.slots.getD i 0#64 = 0#64) : t.occ = 0 := by
  have hnil : (List.range t.n).filter (fun i => t.slot i != 0#64) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a _
    simp only [XImg.slot, hz a, bne_self_eq_false, Bool.false_eq_true, not_false_eq_true]
  simp only [XImg.occ, hnil, List.length_nil]

/-- **The X-map's view invariant at a zeroed map**: all three clauses speak only of occupied slots, so
emptiness alone carries it and there is nothing to restate for the flush's zero step -- this lemma already
takes no entry fact. -/
theorem XInv.init {t : XImg} (hz : ∀ i, t.slots.getD i 0#64 = 0#64) : XInv t where
  nodup i _ _ _ hne := absurd (show t.slot i = 0#64 from hz i) hne
  path i _ hne := absurd (show t.slot i = 0#64 from hz i) hne
  rdist i _ _ _ hne := absurd (show t.slot i = 0#64 from hz i) hne

/-- **A direct-mapped table's shape at the entry.** -/
theorem DOK.init {t : DImg} {inl : Nat} (hlg : t.lg = sideLogOf inl)
    (hlen : t.ws.length = 2 * 2 ^ t.lg) : DOK t where
  lg_pos := by have := sideLogOf_bounds inl; lia
  lg_le := by have := sideLogOf_bounds inl; lia
  len := hlen

/-! ## The other tables at the entry -/

/-- A zeroed direct-mapped table holds no rule body. -/
theorem ruleCellOf_of_zero {t : DImg} (hz : ∀ i, t.ws.getD i 0#64 = 0#64) (i : Nat) :
    ruleCellOf t i = none := by
  simp only [ruleCellOf, hz (2 * i), ↓reduceIte]

/-- A zeroed direct-mapped table holds no level equivalence. -/
theorem leqvCellOf_of_zero {t : DImg} (hz : ∀ i, t.ws.getD i 0#64 = 0#64) (i : Nat) :
    leqvCellOf t i = none := by
  simp only [leqvCellOf, hz (2 * i), ↓reduceIte]

theorem SpareRel.of_empty {σ : RState} {r : DImg} (hs : σ.spareC = {}) (hl : r.spare.length = 65536) (hz : ∀ i, r.spare.getD i 0#64 = 0#64) : SpareRel σ r :=
  ⟨hl, fun i _ => by rw [ruleCellOf_of_zero (t := r.spares) hz i, hs]; exact Std.HashMap.getElem?_empty⟩

theorem SideRel.of_empty {σ : RState} {r q : DImg} (hrc : σ.ruleC = {}) (hqc : σ.leqvC = {})
    (hrlg : r.lg = σ.sideLog) (hqlg : q.lg = σ.sideLog) (hrok : DOK r) (hqok : DOK q)
    (hrz : ∀ i, r.ws.getD i 0#64 = 0#64) (hqz : ∀ i, q.ws.getD i 0#64 = 0#64) (hsp : SpareRel σ r) : SideRel σ r q where
  spare := hsp
  rlg := hrlg
  qlg := hqlg
  rshape := hrok
  qshape := hqok
  rule i := by
    rw [ruleCellOf_of_zero hrz i, ite_self, hrc]
    exact Std.HashMap.getElem?_empty
  leqv i := by
    rw [leqvCellOf_of_zero hqz i, ite_self, hqc]
    exact Std.HashMap.getElem?_empty

/-- **T12's words at the entry**: no cell is full, so there is nothing to say about one. -/
theorem LeqvVals.init {q : DImg} (hz : ∀ i, q.ws.getD i 0#64 = 0#64) : LeqvVals q :=
  fun i _ hne => absurd (hz (2 * i)) hne

/-- **The walk memos' stamps at the entry**: a zeroed area carries the stamp `0`, which is the generation. -/
theorem stampsLe_init {gen : BitVec 32} {walk : List (BitVec 64)} (hgen : gen = 0)
    (hz : ∀ i, walk.getD i 0#64 = 0#64) : Walk.StampsLe gen walk := by
  intro j _
  rw [show Walk.wGen walk j = (walk.getD (2 * j + 1) 0#64).setWidth 32 from rfl, hz (2 * j + 1), hgen]
  decide

/-- **T15 at any state with an empty phase memo**: a zeroed set area
with its shape `LOK`, at the state's `localLog`, and the generation word tied to the state's `lgen` with its two
bounds; every set decodes to `none`. After the zero step the generation and its bounds are the old `LocRel`'s
(`zeroSt` keeps `lgen`), and only the sets are new. -/
theorem locRel_of_empty {σ : RState} {l : LImg} (hloc : σ.loc = {}) (hok : LOK l) (hlg : l.lg = σ.localLog)
    (hgen : l.gen = σ.lgen) (hlt : σ.lgen < 2 ^ LM_GEN_BITS) (hpos : 1 ≤ σ.lgen)
    (hz : ∀ i, l.ws.getD i 0#64 = 0#64) : LocRel σ l where
  ok := hok
  lg := hlg
  gen := hgen
  gen_lt := hlt
  gen_pos := hpos
  sets j _ := by
    rw [hloc, LImg.decSet, if_pos ⟨hz _, hz _⟩]
    exact Std.HashMap.getElem?_empty
  big _ _ := by rw [hloc]; exact Std.HashMap.getElem?_empty

/-! ## The kept tables at any state with empty tables -/

end ConLecheX86.Prove.View
