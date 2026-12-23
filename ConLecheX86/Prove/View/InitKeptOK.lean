import ConLecheX86.Prove.Kept.ModelInit
import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.View.InitWhole

open Kraken.X64

open ConLecheX86.Model X86WP.Heap ConLecheX86.Prove.Store ConLecheX86.Prove.Kept

namespace ConLecheX86.Prove.View

/-! ## The three clamped sizes -/

theorem pairLogOf_bounds (n : Nat) : 12 ≤ pairLogOf n ∧ pairLogOf n ≤ 26 := by
  unfold pairLogOf; omega

theorem sideLogOf_bounds (n : Nat) : 10 ≤ sideLogOf n ∧ sideLogOf n ≤ 24 := by
  unfold sideLogOf; omega

/-! ## The shape records at a zeroed image -/

/-- No slot of a zeroed X-map is occupied, so it has no occupied slot to count. -/
theorem occ_of_zero {t : XImg} (hz : ∀ i, t.slots.getD i 0#64 = 0#64) : t.occ = 0 := by
  have hnil : (List.range t.n).filter (fun i => t.slot i != 0#64) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a _
    simp only [XImg.slot, hz a, bne_self_eq_false, Bool.false_eq_true, not_false_eq_true]
  simp only [XImg.occ, hnil, List.length_nil]

theorem XOK.of_zero {t : XImg} (hlgp : 1 ≤ t.lg) (hlgl : t.lg ≤ 31) (hcount : t.count = 0)
    (htop : t.top = t.count + 1) (hlimit : t.limit = 2 ^ t.lg / 2)
    (hz : ∀ i, t.slots.getD i 0#64 = 0#64) (hslen : t.slots.length = t.n)
    (hrlim1 : 1 ≤ t.rlim) (hrlimle : t.rlim ≤ cXrec) (hrlen : t.recs.length = 4 * t.rlim)
    (hmwrap : t.mbase.toNat + 8 * t.slots.length < 2 ^ 64)
    (hrwrap : t.rbase.toNat + 8 * t.recs.length < 2 ^ 64) : XOK t where
  lg_pos := hlgp
  lg_le := hlgl
  len := hslen
  count := by rw [hcount, occ_of_zero hz]
  limit := by omega
  limit_lt := by
    rw [hlimit, show t.n = 2 ^ t.lg from rfl]
    exact Nat.div_lt_self (Nat.two_pow_pos _) (by omega)
  idx i _ hne := absurd (show t.slot i = 0#64 from hz i) hne
  top_pos := by omega
  top_le := by omega
  rlim_le := hrlimle
  rlen := hrlen
  mwrap := hmwrap
  rwrap := hrwrap

/-- **The X-map's view invariant at a zeroed map**: all three clauses speak only of occupied slots, so
emptiness alone carries it and there is nothing to restate for the flush's zero step -- this lemma already
takes no entry fact. -/
theorem XInv.init {t : XImg} (hz : ∀ i, t.slots.getD i 0#64 = 0#64) : XInv t where
  nodup i _ _ _ hne := absurd (show t.slot i = 0#64 from hz i) hne
  path i _ hne := absurd (show t.slot i = 0#64 from hz i) hne
  rdist i _ _ _ hne := absurd (show t.slot i = 0#64 from hz i) hne

theorem PairOK.of_zero {p : PairImg} (hlgl : p.lg ≤ 26)
    (hlen : p.ws.length = 4 * p.n) (hwrap : p.base.toNat + 8 * p.ws.length < 2 ^ 64) : PairOK p where
  lg_le := hlgl
  len := hlen
  wrap := hwrap

/-- **The PAIR's shape at the entry**: `PairOK.of_zero` with the entry's `pairLogOf inl`. -/
theorem PairOK.init {p : PairImg} {inl : Nat} (hlg : p.lg = pairLogOf inl)
    (hlen : p.ws.length = 4 * p.n) (hwrap : p.base.toNat + 8 * p.ws.length < 2 ^ 64) : PairOK p :=
  PairOK.of_zero (by have := pairLogOf_bounds inl; omega) hlen hwrap

/-- **A direct-mapped table's shape at the entry.** -/
theorem DOK.init {t : DImg} {inl : Nat} (hlg : t.lg = sideLogOf inl)
    (hlen : t.ws.length = 2 * 2 ^ t.lg) : DOK t where
  lg_pos := by have := sideLogOf_bounds inl; omega
  lg_le := by have := sideLogOf_bounds inl; omega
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

theorem SideRel.of_empty {σ : RState} {r q : DImg} (hrc : σ.ruleC = {}) (hqc : σ.leqvC = {})
    (hrlg : r.lg = σ.sideLog) (hqlg : q.lg = σ.sideLog) (hrok : DOK r) (hqok : DOK q)
    (hrz : ∀ i, r.ws.getD i 0#64 = 0#64) (hqz : ∀ i, q.ws.getD i 0#64 = 0#64) : SideRel σ r q where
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

/-- The same, for the rule table's words. -/
theorem word_zero {t : DImg} (hz : ∀ i, t.ws.getD i 0#64 = 0#64) (i : Nat) :
    t.w0 i = 0#64 := hz (2 * i)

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
