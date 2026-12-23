import ConLecheX86.F2.Prove.F11.Blk.ReadBlockCuts2
import ConLecheX86.Prove.F9.Halves
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Prove.F11.StreamRO
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons words32RO_append)
open ConLecheX86.Prove.F9.Pin (halves halves_cons halves_length halves_getD unpack64_split add4_add4)
open ConLecheX86.Prove.F11 (Exact Exact.emp Exact.sepConj Exact.pointsTo8RO Exact.merge)

namespace ConLecheX86.F2.Prove.F11.Blk.RbLoops
open_if_ns ConLecheX86.Prove.F11.Blk.RbLoops ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

/-! ## Read-only u32 lists -/

theorem pts64RO_halves (a w : BitVec 64) :
    (a ↦₆₄ᵣ w) = (a ↦₃₂ᵣ w.extractLsb' 0 32) ∗ ((a + 4#64) ↦₃₂ᵣ w.extractLsb' 32 32) := by
  rw [pointsTo64RO_eq_pointsToBytesRO, unpack64_split, pointsToBytesRO_append, pointsTo32RO_eq_pointsToBytesRO,
    pointsTo32RO_eq_pointsToBytesRO, unpack32_length]

/-- **A read-only word list is its u32 halves.** -/
theorem wordsRO_halves (a : BitVec 64) (ws : List (BitVec 64)) : (a ↦₆₄ᵣ* ws) = (a ↦₃₂ᵣ* halves ws) := by
  induction ws generalizing a with
  | nil => rfl
  | cons w ws ih =>
    rw [pointsToWords64RO_cons, halves_cons, pointsToWords32RO_cons, pointsToWords32RO_cons, pts64RO_halves, ih,
      add4_add4, sepConj_assoc]

theorem exact_bytesRO : ∀ (a : BitVec 64) (bs : List (BitVec 8)), Exact (a ↦ᵣ bs)
  | a, [] => by rw [pointsToBytesRO_nil]; exact Exact.emp
  | a, b :: bs => by rw [pointsToBytesRO_cons]; exact (Exact.pointsTo8RO a b).sepConj (exact_bytesRO _ bs)

theorem exact_words32RO : ∀ (a : BitVec 64) (vs : List (BitVec 32)), Exact (a ↦₃₂ᵣ* vs)
  | a, [] => by rw [pointsToWords32RO_nil]; exact Exact.emp
  | a, v :: vs => by
    rw [pointsToWords32RO_cons, pointsTo32RO_eq_pointsToBytesRO]
    exact (exact_bytesRO a _).sepConj (exact_words32RO _ vs)

theorem roPlain_words32RO : ∀ (a : BitVec 64) (vs : List (BitVec 32)), ROPlain (a ↦₃₂ᵣ* vs)
  | a, [] => by rw [pointsToWords32RO_nil]; exact ROPlain.emp
  | a, v :: vs => by
    rw [pointsToWords32RO_cons]
    exact (ROPlain.pointsTo32RO a v).sepConj (roPlain_words32RO _ vs)

/-- A read-only u32 list: the cells before `i`, the `n` cells from `i`, the cells after. -/
theorem words32RO_slice (a : BitVec 64) (vs : List (BitVec 32)) (i n : Nat) (h : i + n ≤ vs.length) :
    (a ↦₃₂ᵣ* vs) = (a ↦₃₂ᵣ* vs.take i) ∗ ((a + BitVec.ofNat 64 (4 * i)) ↦₃₂ᵣ* (vs.drop i).take n) ∗
      ((a + BitVec.ofNat 64 (4 * (i + n))) ↦₃₂ᵣ* vs.drop (i + n)) := by
  have e1 := words32RO_append a (vs.take i) (vs.drop i)
  rw [List.take_append_drop, List.length_take_of_le (by omega)] at e1
  have e2 := words32RO_append (a + BitVec.ofNat 64 (4 * i)) ((vs.drop i).take n) ((vs.drop i).drop n)
  rw [List.take_append_drop, List.length_take_of_le (by simp; omega), List.drop_drop] at e2
  rw [e1, e2]
  have e3 : a + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 (4 * n) = a + BitVec.ofNat 64 (4 * (i + n)) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega
  rw [e3]

/-- **A copy of a run of a read-only u32 list**, the list staying whole. -/
theorem ro32_take (a : BitVec 64) (vs : List (BitVec 32)) (i : Nat) (D : List (BitVec 32))
    (h : i + D.length ≤ vs.length) (hD : (vs.drop i).take D.length = D) :
    (a ↦₃₂ᵣ* vs) ⊢ (a ↦₃₂ᵣ* vs) ∗ ((a + BitVec.ofNat 64 (4 * i)) ↦₃₂ᵣ* D) := by
  rw [words32RO_slice a vs i D.length h, hD]
  refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_left (Lend.dup (roPlain_words32RO _ D)))) ?_
  xent

/-- **A copy of a run of a read-only u32 list given back.** -/
theorem ro32_give (a : BitVec 64) (vs : List (BitVec 32)) (i : Nat) (D : List (BitVec 32))
    (h : i + D.length ≤ vs.length) (hD : (vs.drop i).take D.length = D) :
    (a ↦₃₂ᵣ* vs) ∗ ((a + BitVec.ofNat 64 (4 * i)) ↦₃₂ᵣ* D) ⊢ (a ↦₃₂ᵣ* vs) := by
  rw [words32RO_slice a vs i D.length h, hD]
  refine SepProp.entails_trans ?_ (sepConj_mono_right (sepConj_mono_left (exact_words32RO _ D).merge))
  xent

/-! ## A level-parameter list of BLOCK -/

/-- The u32 cells of a list of handles. -/
def lpsCells (lps : List Handle) : List (BitVec 32) := lps.map (BitVec.ofNat 32)

@[simp] theorem lpsCells_length (lps : List Handle) : (lpsCells lps).length = lps.length := by
  simp [lpsCells]

theorem u32At_lt (ws : List (BitVec 64)) (o j : Nat) : F1.Decl.u32At ws o j < 2 ^ 32 := by
  unfold F1.Decl.u32At; exact Nat.mod_lt _ (by decide)

/-- The handles of a list of BLOCK are below `2^32`, and so is its length. -/
theorem lpsAt_lt {ws : List (BitVec 64)} {top o : Nat} {l : List Handle} (h : F1.Decl.LpsAt ws top o l) :
    l.length < 2 ^ 32 ∧ ∀ x ∈ l, x < 2 ^ 32 := by
  refine ⟨h.2.1 ▸ u32At_lt ws o 0, fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [← h.2.2 i hi]; exact u32At_lt ws o _

/-- Equal cells are equal lists (handles below `2^32`). -/
theorem lpsCells_inj : ∀ {a b : List Handle}, (∀ x ∈ a, x < 2 ^ 32) → (∀ x ∈ b, x < 2 ^ 32) →
    lpsCells a = lpsCells b → a = b
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp [lpsCells] at h
  | _ :: _, [], _, _, h => by simp [lpsCells] at h
  | x :: a, y :: b, ha, hb, h => by
    simp only [lpsCells, List.map_cons, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hx := ha x (by simp)
    have hy := hb y (by simp)
    have e : x = y := by
      have := congrArg BitVec.toNat h1
      simp only [BitVec.toNat_ofNat] at this
      rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
    rw [e, lpsCells_inj (fun z hz => ha z (by simp [hz])) (fun z hz => hb z (by simp [hz])) h2]

theorem halves_getElem (ws : List (BitVec 64)) (o j : Nat) (h : 2 * o + j < (halves ws).length) :
    (halves ws)[2 * o + j] = BitVec.ofNat 32 (F1.Decl.u32At ws o j) := by
  apply BitVec.eq_of_toNat_eq
  rw [← halves_getD ws o j, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]

/-- **The u32 run of a list of BLOCK**: its count, then its handles. -/
theorem halves_lps {ws : List (BitVec 64)} {top l : Nat} {lps : List Handle}
    (h : F1.Decl.LpsAt ws top l lps) (htop : top ≤ ws.length) :
    ((halves ws).drop (2 * l)).take (lps.length + 1) = BitVec.ofNat 32 lps.length :: lpsCells lps := by
  have h1 := h.1
  simp only [F1.Decl.lpsWords] at h1
  have hlen : 2 * l + (lps.length + 1) ≤ (halves ws).length := by rw [halves_length]; omega
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_cons, lpsCells_length]; omega
  · intro n h1' h2'
    have hn : 2 * l + n < (halves ws).length := by
      simp only [List.length_take, List.length_drop] at h1'; omega
    rw [List.getElem_take, List.getElem_drop, halves_getElem ws l n hn]
    cases n with
    | zero => simp only [List.getElem_cons_zero]; rw [h.2.1]
    | succ k =>
      simp only [List.getElem_cons_succ, lpsCells, List.getElem_map]
      have hk : k < lps.length := by simp at h2'; omega
      rw [h.2.2 k hk]

/-- The list's cells, count first. -/
def lpsList (lps : List Handle) : List (BitVec 32) := BitVec.ofNat 32 lps.length :: lpsCells lps

theorem lpsList_eq (L : BitVec 64) (lps : List Handle) :
    (L ↦₃₂ᵣ* lpsList lps) = ((L ↦₃₂ᵣ BitVec.ofNat 32 lps.length) ∗ ((L + 4#64) ↦₃₂ᵣ* lpsCells lps)) := rfl

/-- **A copy of a list of BLOCK**, BLOCK staying whole. -/
theorem lps_take (b : Blk) {L : BitVec 64} {lps : List Handle} (h : b.LpsL L lps) (htop : b.top ≤ b.bw.length) :
    (b.bb ↦₆₄ᵣ* b.bw) ⊢ (b.bb ↦₆₄ᵣ* b.bw) ∗ (L ↦₃₂ᵣ* lpsList lps) := by
  obtain ⟨l, rfl, hl⟩ := h
  have hs := halves_lps hl htop
  have h1 := hl.1
  simp only [F1.Decl.lpsWords] at h1
  rw [wordsRO_halves]
  have := ro32_take b.bb (halves b.bw) (2 * l) (lpsList lps)
    (by simp only [lpsList, List.length_cons, lpsCells_length, halves_length]; omega)
    (by simp only [lpsList, List.length_cons, lpsCells_length]; exact hs)
  rwa [show 4 * (2 * l) = 8 * l by omega] at this

/-- **A copy of a list of BLOCK given back.** -/
theorem lps_give (b : Blk) {L : BitVec 64} {lps : List Handle} (h : b.LpsL L lps) (htop : b.top ≤ b.bw.length) :
    (b.bb ↦₆₄ᵣ* b.bw) ∗ (L ↦₃₂ᵣ* lpsList lps) ⊢ (b.bb ↦₆₄ᵣ* b.bw) := by
  obtain ⟨l, rfl, hl⟩ := h
  have hs := halves_lps hl htop
  have h1 := hl.1
  simp only [F1.Decl.lpsWords] at h1
  rw [wordsRO_halves]
  have := ro32_give b.bb (halves b.bw) (2 * l) (lpsList lps)
    (by simp only [lpsList, List.length_cons, lpsCells_length, halves_length]; omega)
    (by simp only [lpsList, List.length_cons, lpsCells_length]; exact hs)
  rwa [show 4 * (2 * l) = 8 * l by omega] at this

/-- The list's address is readable: `4 (|lps| + 1)` bytes from `L` inside BLOCK. -/
theorem lps_rd [XHost] (b : Blk) {L : BitVec 64} {lps : List Handle} (h : b.LpsL L lps)
    (htop : b.top ≤ b.bw.length) (hacc : b.acc) :
    RdOK L (4 * (lps.length + 1)) := by
  obtain ⟨l, rfl, hl⟩ := h
  have h1 := hl.1
  simp only [F1.Decl.lpsWords] at h1
  exact hacc.sub _ _ (by omega)

/-! ## The split of a BLOCK entry (E1's `split_some`, `parts_len`, from the records' kinds) -/

theorem splitRecs_kinds : ∀ (l : List CInfoH), (∀ i (hi : i < l.length), F1.Decl.ciKind l[i] = 3) →
    ∃ rs, blockSplitRecs l = some rs ∧ rs.length = l.length
  | [], _ => ⟨[], rfl, rfl⟩
  | c :: rest, h => by
    have hc := h 0 (by simp)
    obtain ⟨rs, h1, h2⟩ := splitRecs_kinds rest (fun i hi => by
      have := h (i + 1) (by simp; omega); rwa [List.getElem_cons_succ] at this)
    cases c with
    | recInfo cvR mI rP isK rules =>
      exact ⟨(cvR, mI, rP, isK, rules) :: rs, by simp [blockSplitRecs, h1], by simp [h2]⟩
    | _ => simp [F1.Decl.ciKind] at hc

theorem splitCtors_kinds : ∀ (l : List CInfoH) (nC : Nat), nC ≤ l.length →
    (∀ i (hi : i < l.length), F1.Decl.ciKind l[i] = if i < nC then 2 else 3) →
    ∃ q, blockSplitCtors l = some q ∧ q.1.length = nC ∧ q.2.length = l.length - nC
  | [], 0, _, _ => ⟨([], []), rfl, rfl, rfl⟩
  | [], _ + 1, hl, _ => absurd hl (by simp)
  | c :: rest, 0, _, h => by
    obtain ⟨rs, h1, h2⟩ := splitRecs_kinds (c :: rest) (fun i hi => by simpa using h i hi)
    have hc := h 0 (by simp)
    cases c with
    | ctorInfo => simp [F1.Decl.ciKind] at hc
    | _ => exact ⟨([], rs), by simp [blockSplitCtors, h1], rfl, by simp [h2]⟩
  | c :: rest, nC + 1, hl, h => by
    have hc := h 0 (by simp)
    obtain ⟨q, h1, h2, h3⟩ := splitCtors_kinds rest nC (by simp at hl; omega)
      (fun i hi => by
        have := h (i + 1) (by simp; omega); rw [List.getElem_cons_succ] at this; rw [this]
        by_cases hi' : i < nC
        · simp [hi', show i + 1 < nC + 1 by omega]
        · simp [hi', show ¬ i + 1 < nC + 1 by omega])
    cases c with
    | ctorInfo cvC nP nF T' =>
      refine ⟨((cvC, nP, nF) :: q.1, q.2), by simp [blockSplitCtors, h1], by simp [h2], ?_⟩
      simp only [List.length_cons]; omega
    | _ => simp [F1.Decl.ciKind] at hc

/-- **A block whose records are `nT` TYPEs, `nC` CTORs, `nR` RECs in this order splits**, into parts of these
lengths. -/
theorem split_kinds : ∀ (block : List CInfoH) (nT nC nR : Nat), block.length = nT + nC + nR →
    (∀ i (hi : i < block.length), F1.Decl.ciKind block[i] =
      if i < nT then 1 else if i < nT + nC then 2 else 3) →
    ∃ q, blockSplit block = some q ∧ q.1.length = nT ∧ q.2.1.length = nC ∧ q.2.2.length = nR
  | [], 0, nC, nR, hl, _ => by
    simp only [List.length_nil] at hl
    exact ⟨([], [], []), rfl, rfl, by simp; omega, by simp; omega⟩
  | [], _ + 1, _, _, hl, _ => absurd hl (by simp; omega)
  | c :: rest, 0, nC, nR, hl, h => by
    obtain ⟨q, h1, h2, h3⟩ := splitCtors_kinds (c :: rest) nC (by omega) (fun i hi => by simpa using h i hi)
    have hc := h 0 (by simp)
    cases c with
    | indInfo => simp [F1.Decl.ciKind] at hc; split at hc <;> simp at hc
    | _ => exact ⟨([], q.1, q.2), by simp [blockSplit, h1], rfl, h2, by rw [h3]; omega⟩
  | c :: rest, nT + 1, nC, nR, hl, h => by
    have hc := h 0 (by simp)
    obtain ⟨q, h1, h2, h3, h4⟩ := split_kinds rest nT nC nR (by simp at hl; omega)
      (fun i hi => by
        have := h (i + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at this
        rw [this]
        by_cases h1 : i < nT
        · simp [h1]
        · by_cases h2 : i < nT + nC
          · simp [h1, h2, show ¬ i + 1 < nT + 1 by omega, show i + 1 < nT + 1 + nC by omega]
          · simp [h1, h2, show ¬ i + 1 < nT + 1 by omega, show ¬ i + 1 < nT + 1 + nC by omega])
    cases c with
    | indInfo cvT caps => exact ⟨(cvT :: q.1, q.2), by simp [blockSplit, h1], by simp [h2], h3, h4⟩
    | _ => simp [F1.Decl.ciKind] at hc

end ConLecheX86.F2.Prove.F11.Blk.RbLoops
