import ConLecheX86.Prove.F11.G4.P4BlockSpec
import ConLecheX86.Prove.F11.TierLend
import X86WP.Heap.Words

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.Part144.Cbc

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G4.P4

namespace SlotAux

theorem addr24_succ (A : BitVec 64) (j : Nat) :
    A + 24#64 + BitVec.ofNat 64 (24 * j) = A + BitVec.ofNat 64 (24 * (j + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 24 + BitVec.ofNat 64 (24 * j) = BitVec.ofNat 64 (24 * (j + 1))
  rw [BitVec.ofNat_add_ofNat]
  congr 1
  omega

/-- The array splits at slot `j`: the slots before it, the slot itself at `A + 24 j`, the slots after. -/
theorem slotArr_split (A : BitVec 64) (sls : List ClassSlot) (Ps : List (BitVec 64)) (j : Nat)
    (hj : j < sls.length) (hP : Ps.length = sls.length) :
    Dread.slotArr A sls Ps =
      Dread.slotArr A (sls.take j) (Ps.take j) ∗
        (Dread.slotCells (A + BitVec.ofNat 64 (24 * j)) sls[j] (Ps.getD j 0#64) ∗
          Dread.slotArr (A + BitVec.ofNat 64 (24 * j) + 24#64) (sls.drop (j + 1)) (Ps.drop (j + 1))) := by
  induction j generalizing A sls Ps with
  | zero =>
    match sls, Ps, hP with
    | sl :: sls, P :: Ps, _ =>
      simp [Dread.slotArr]
  | succ j ih =>
    match sls, Ps, hP with
    | sl :: sls, P :: Ps, hP =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hP hj
      have := ih (A + 24#64) sls Ps (by omega) hP
      simp only [Dread.slotArr, List.take_succ_cons, List.drop_succ_cons, List.getElem_cons_succ,
        List.getD_cons_succ]
      rw [this, addr24_succ, sepConj_assoc]

/-- The left side of a `∗` holds somewhere. -/
theorem holds_left {P Q : SepProp} {h : Heap} (hh : (P ∗ Q).holds h) : ∃ h1, P.holds h1 := by
  obtain ⟨h1, h2, -, -, hP, -⟩ := hh
  exact ⟨h1, hP⟩

/-- The right side of a `∗` holds somewhere. -/
theorem holds_right {P Q : SepProp} {h : Heap} (hh : (P ∗ Q).holds h) : ∃ h2, Q.holds h2 := by
  obtain ⟨h1, h2, -, -, -, hQ⟩ := hh
  exact ⟨h2, hQ⟩

/-- A pure fact in front of an assertion that holds. -/
theorem pure_of_holds {φ : Prop} {P : SepProp} {h : Heap} (hh : (⌜φ⌝ ∗ P).holds h) : φ := by
  rw [pure_sepConj] at hh
  exact hh.1

theorem false_of_pure_holds {hp : Heap} (hh : (⌜False⌝ : SepProp).holds hp) : False := hh.2

/-- An assertion that a memory satisfies holds on a heap. -/
theorem holds_of_sat {P : SepProp} {m : Mem 64} (h : m ⊨ P) : ∃ hp : Heap, P.holds hp := by
  obtain ⟨hp, hh, -⟩ := h
  exact ⟨hp, hh⟩

/-- Every slot whose payload chunk is in the heap fits its u32 cells. -/
theorem chunks_fits : ∀ (sls : List ClassSlot) (Ps : List (BitVec 64)) (u w : BitVec 64) (h : Heap),
    Ps.length = sls.length → (Dread.chunks sls Ps u w).holds h →
      ∀ sl ∈ sls, G4T.MinorSlot.SlotFits sl := by
  intro sls
  induction sls with
  | nil => intro _ _ _ _ _ _ sl hsl; exact absurd hsl (List.not_mem_nil)
  | cons sl sls ih =>
    intro Ps u w h hP hh sl' hsl'
    match Ps, hP with
    | P :: Ps, hP =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hP
      obtain ⟨mm, hh⟩ : ∃ mm : BitVec 64, (Dread.chunk sl u mm P ∗ Dread.chunks sls Ps mm w).holds h := hh
      rcases List.mem_cons.mp hsl' with rfl | hmem
      · obtain ⟨h1, h1h⟩ := holds_left hh
        exact (pure_of_holds h1h).2.2
      · obtain ⟨h2, h2h⟩ := holds_right hh
        exact ih Ps mm w h2 hP h2h sl' hmem

/-- Every slot of a SLOT region fits its u32 cells. -/
theorem slotsReg_fits {sls : List ClassSlot} {A M w : BitVec 64} {h : Heap}
    (hh : (Dread.SlotsReg sls A M w).holds h) : ∀ sl ∈ sls, G4T.MinorSlot.SlotFits sl := by
  unfold Dread.SlotsReg at hh
  obtain ⟨Ps, hh⟩ := hh
  dsimp only at hh
  have hlen := (pure_of_holds hh).1
  rw [pure_sepConj] at hh
  obtain ⟨hc, hs⟩ := holds_right hh.2
  obtain ⟨hc2, hs2⟩ := holds_right hs
  obtain ⟨hc3, hs3⟩ := holds_right hs2
  exact chunks_fits sls Ps _ w hc3 hlen hs3

/-- A word list grown by one word at its end. -/
theorem words64_snoc : ∀ (a : BitVec 64) (ws : List (BitVec 64)) (w : BitVec 64),
    (a ↦₆₄* (ws ++ [w])) = (a ↦₆₄* ws) ∗ ((a + BitVec.ofNat 64 (8 * ws.length)) ↦₆₄ w) := by
  intro a ws
  induction ws generalizing a with
  | nil =>
    intro w
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, pointsToWords64_nil, emp_sepConj]
    rw [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := a.isLt
    omega
  | cons v ws ih =>
    intro w
    have haddr : a + 8#64 + BitVec.ofNat 64 (8 * ws.length)
        = a + BitVec.ofNat 64 (8 * (ws.length + 1)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have := a.isLt
      omega
    simp only [List.cons_append, pointsToWords64_cons, List.length_cons]
    rw [ih (a + 8#64) w, haddr, sepConj_assoc]

/-- The low half of the KEY word is `KEY_CNAME`. -/
theorem key_word_lo (ind lvls : Nat) :
    (BitVec.ofNat 64 ind ||| BitVec.ofNat 64 lvls <<< 32).extractLsb' 0 32 = BitVec.ofNat 32 ind := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h2 : i < 64 := by omega
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat, Nat.zero_add,
    show (decide (i < 32)) = true from decide_eq_true hi,
    show (decide (i < 64)) = true from decide_eq_true h2,
    Bool.true_and, Bool.and_true, Bool.not_true, Bool.false_and, Bool.and_false, Bool.or_false]

/-- The high half of the KEY word is `KEY_LVLS`. -/
theorem key_word_hi (ind lvls : Nat) (h : ind < 2 ^ 32) :
    (BitVec.ofNat 64 ind ||| BitVec.ofNat 64 lvls <<< 32).extractLsb' 32 32 = BitVec.ofNat 32 lvls := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h2 : ind < 2 ^ (32 + i) :=
    Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega))
  have hlo : ind.testBit (32 + i) = false := by
    first
      | exact Nat.testBit_lt_two_pow h2
      | simp [Nat.testBit_to_div_mod, Nat.div_eq_of_lt h2]
      | simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h2]
  have h4 : 32 + i < 64 := by omega
  have h5 : i < 64 := by omega
  have h6 : ¬ (32 + i < 32) := by omega
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat, hlo,
    show (decide (i < 32)) = true from decide_eq_true hi,
    show (decide (i < 64)) = true from decide_eq_true h5,
    show (decide (32 + i < 64)) = true from decide_eq_true h4,
    show (decide (32 + i < 32)) = false from decide_eq_false h6,
    show 32 + i - 32 = i from by omega,
    Bool.true_and, Bool.and_true, Bool.not_false, Bool.false_and, Bool.and_false, Bool.false_or,
    Bool.or_false]

/-- The low half of the count word is `KEY_NDS`. -/
theorem nds_word_lo (n : Nat) :
    (BitVec.ofNat 64 n).extractLsb' 0 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h2 : i < 64 := by omega
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, Nat.zero_add,
    show (decide (i < 32)) = true from decide_eq_true hi,
    show (decide (i < 64)) = true from decide_eq_true h2,
    Bool.true_and, Bool.and_true]

/-- The high half of the count word is `KEY_NPC` = 0. -/
theorem nds_word_hi (n : Nat) (h : n < 2 ^ 32) :
    (BitVec.ofNat 64 n).extractLsb' 32 32 = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h2 : n < 2 ^ (32 + i) :=
    Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega))
  have hlo : n.testBit (32 + i) = false := by
    first
      | exact Nat.testBit_lt_two_pow h2
      | simp [Nat.testBit_to_div_mod, Nat.div_eq_of_lt h2]
      | simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h2]
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, hlo, Bool.and_false]
  simp

/-! ## The KEY record out of the array's free tail, and back as three words -/

/-- Two offsets added to one address. -/
theorem addr_add (A : BitVec 64) (i j : Nat) :
    A + BitVec.ofNat 64 i + BitVec.ofNat 64 j = A + BitVec.ofNat 64 (i + j) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem region_peel (a b : BitVec 64) (i n : Nat) (hi : i ≤ n) (hn : n ≤ 2 ^ 64)
    (hb : b = a + BitVec.ofNat 64 i) : memRegion a n = memRegion a i ∗ memRegion b (n - i) := by
  subst hb
  rw [← memRegion_split a i (n - i) (by omega), show i + (n - i) = n by omega]

theorem region_split_key (a : BitVec 64) (n : Nat) (h24 : 24 ≤ n) (hn : n ≤ 2 ^ 64) :
    memRegion a n = memRegion a 4 ∗ memRegion (a + 4#64) 4 ∗ memRegion (a + 8#64) 8 ∗
      memRegion (a + 16#64) 4 ∗ memRegion (a + 20#64) 4 ∗ memRegion (a + 24#64) (n - 24) := by
  have e1 := region_peel a (a + 4#64) 4 n (by omega) hn rfl
  have e2 := region_peel (a + 4#64) (a + 8#64) 4 (n - 4) (by omega) (by omega) (by rw [addr_add])
  have e3 := region_peel (a + 8#64) (a + 16#64) 8 (n - 8) (by omega) (by omega) (by rw [addr_add])
  have e4 := region_peel (a + 16#64) (a + 20#64) 4 (n - 16) (by omega) (by omega) (by rw [addr_add])
  have e5 := region_peel (a + 20#64) (a + 24#64) 4 (n - 20) (by omega) (by omega) (by rw [addr_add])
  rw [show n - 4 - 4 = n - 8 by omega] at e2
  rw [show n - 8 - 8 = n - 16 by omega] at e3
  rw [show n - 16 - 4 = n - 20 by omega] at e4
  rw [show n - 20 - 4 = n - 24 by omega] at e5
  rw [e1, e2, e3, e4, e5]

theorem key_word0_close (A : BitVec 64) (ind lvls : Nat) (h : ind < 2 ^ 32) :
    ((A ↦₃₂ BitVec.ofNat 32 ind) ∗ ((A + 4#64) ↦₃₂ BitVec.ofNat 32 lvls))
      = (A ↦₆₄ (BitVec.ofNat 64 ind ||| BitVec.ofNat 64 lvls <<< 32)) := by
  rw [pointsTo64_halves, key_word_lo, key_word_hi ind lvls h]

theorem key_word2_close (A : BitVec 64) (n : Nat) (h : n < 2 ^ 32) :
    ((A ↦₃₂ BitVec.ofNat 32 n) ∗ ((A + 4#64) ↦₃₂ 0#32)) = (A ↦₆₄ BitVec.ofNat 64 n) := by
  rw [pointsTo64_halves, nds_word_lo, nds_word_hi n h]

/-- Three written words at the end of the array are one more record of it. -/
theorem key_record_close (K : BitVec 64) (kw : List (BitVec 64)) (w0 w1 w2 : BitVec 64) :
    (K ↦₆₄* (kw ++ [w0, w1, w2])) =
      (K ↦₆₄* kw) ∗ ((K + BitVec.ofNat 64 (8 * kw.length)) ↦₆₄ w0) ∗
        ((K + BitVec.ofNat 64 (8 * kw.length + 8)) ↦₆₄ w1) ∗
          ((K + BitVec.ofNat 64 (8 * kw.length + 16)) ↦₆₄ w2) := by
  have hre : kw ++ [w0, w1, w2] = ((kw ++ [w0]) ++ [w1]) ++ [w2] := by simp
  rw [hre, words64_snoc, words64_snoc, words64_snoc]
  simp only [List.length_append, List.length_cons, List.length_nil]
  rw [show 8 * (kw.length + 1) = 8 * kw.length + 8 by omega,
    show 8 * (kw.length + 1 + 1) = 8 * kw.length + 16 by omega, sepConj_assoc, sepConj_assoc]

/-! ## The allocator's rounding, and the classes of a prefix of the slots -/

/-- `round8` lands on a multiple of eight. -/
theorem round8_mod8 (n : Nat) : round8 n % 8 = 0 := by
  show (n + 7) / 8 * 8 % 8 = 0
  omega

/-- `round8` only grows. -/
theorem round8_ge (n : Nat) : n ≤ round8 n := by
  show n ≤ (n + 7) / 8 * 8
  omega

/-- Room for `n` bytes up to a multiple of eight is room for `round8 n`. -/
theorem round8_le_of_le (n m : Nat) (h : n ≤ m) (hm : m % 8 = 0) : round8 n ≤ m := by
  show (n + 7) / 8 * 8 ≤ m
  omega

/-- The classes of a prefix of the slots are no more than all of them. -/
theorem classes_take_le (sls : List ClassSlot) (n : Nat) :
    (ClassRead.classes (sls.take n)).length ≤ (ClassRead.classes sls).length := by
  have hsplit : sls.take n ++ sls.drop n = sls := List.take_append_drop n sls
  have h : ClassRead.classes sls
      = ClassRead.classes (sls.take n) ++ ClassRead.classes (sls.drop n) := by
    unfold ClassRead.classes
    rw [← List.filterMap_append, hsplit]
  rw [h, List.length_append]
  omega

/-- A pure fact in front of the frame. -/
theorem wpS_pure_front [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {φ : Prop} {P : SepProp} (h : φ → wpS p Q E s (Satisfies P)) :
    wpS p Q E s (Satisfies (⌜φ⌝ ∗ P)) := by
  intro m hm
  rw [pure_sepConj] at hm
  obtain ⟨hh, ⟨hφ, hp⟩, hk⟩ := hm
  exact h hφ m ⟨hh, hp, hk⟩

/-- Closing an existential of the cut's assertion back, at the memory. -/
theorem sat_exists_intro {α : Sort _} {P : α → SepProp} {m : Mem 64} (x : α) (h : m ⊨ P x) :
    m ⊨ (∃∗ y, P y) := by
  obtain ⟨hh, hp, hk⟩ := h
  exact ⟨hh, ⟨x, hp⟩, hk⟩

/-- Closing a pure fact of the cut's assertion back, at the memory. -/
theorem sat_pure_intro {φ : Prop} {P : SepProp} {m : Mem 64} (hφ : φ) (h : m ⊨ P) :
    m ⊨ (⌜φ⌝ ∗ P) := by
  obtain ⟨hh, hp, hk⟩ := h
  refine ⟨hh, ?_, hk⟩
  rw [pure_sepConj]
  exact ⟨hφ, hp⟩

/-- An existential in front of the frame. -/
theorem wpS_exists_front [XHost] {α : Type} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P : α → SepProp}
    (h : ∀ x, wpS p Q E s (Satisfies (P x))) : wpS p Q E s (Satisfies (∃∗ x, P x)) := by
  intro m hm
  obtain ⟨hh, ⟨x, hx⟩, hk⟩ := hm
  exact h x m ⟨hh, hx, hk⟩

/-- **Any fact the assertion's heap forces, as a hypothesis of the rest of the proof.** `wpS_pure_front`
reads a `⌜φ⌝` that stands at the FRONT of the assertion; a cut's row often asks for something that holds of
every heap the assertion holds on without standing there as a pure factor — the made records' shape facts,
for instance, which sit inside a chain's own per-element pure parts. This takes that implication and hands
the fact to the continuation. -/
theorem wpS_fact_front [XHost] {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {φ : Prop} {P : SepProp}
    (hφ : ∀ hp : Heap, P.holds hp → φ) (h : φ → wpS p Q E s (Satisfies P)) :
    wpS p Q E s (Satisfies P) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := hm
  exact h (hφ _ hp) m ⟨hh, hp, hk⟩

/-- The ds lists of the classes, owned, one per KEY record. -/
def dsOwn [XHost] : List (BitVec 64) → List ClassKey → SepProp
  | _ :: a :: _ :: kw, k :: ks => IbList a (k.ds.map (BitVec.ofNat 32)) ∗ dsOwn kw ks
  | _, _ => emp

/-- The read-only mirror of `dsOwn`: what the lending rule hands to the callee. -/
def dsRO [XHost] : List (BitVec 64) → List ClassKey → SepProp
  | _ :: a :: _ :: kw, k :: ks =>
      ConLecheX86.Prove.F9.pointsToWords32RO a (k.ds.map (BitVec.ofNat 32)) ∗ dsRO kw ks
  | _, _ => emp

/-- What the segments hold besides the ds lists: per key the bytes before the list and the bytes after it,
with the room cursor of each key given explicitly. -/
def keyPads [XHost] :
    List (BitVec 64) → List ClassKey → List (BitVec 64) → BitVec 64 → BitVec 64 → SepProp
  | [], [], _, q, q' => ⌜q = q'⌝
  | _ :: a :: _ :: kw, k :: ks, q2 :: qs, q, q' =>
      ⌜q.toNat ≤ a.toNat ∧ a.toNat + round8 (4 * k.ds.length) ≤ q2.toNat ∧ ∀ d ∈ k.ds, d < 2 ^ 32⌝ ∗
        (memRegion q (a.toNat - q.toNat) ∗
          memRegion (a + BitVec.ofNat 64 (4 * k.ds.length)) (q2.toNat - a.toNat - 4 * k.ds.length) ∗
          keyPads kw ks qs q2 q')
  | _, _, _, _, _ => ⌜False⌝

theorem keySegs_cons [XHost] (w1 a1 n1 : BitVec 64) (kw : List (BitVec 64)) (k1 : ClassKey)
    (ks : List ClassKey) (q q' : BitVec 64) :
    keySegs (w1 :: a1 :: n1 :: kw) (k1 :: ks) q q' = ∃∗ q2 : BitVec 64,
      ⌜q.toNat ≤ a1.toNat ∧ a1.toNat + round8 (4 * k1.ds.length) ≤ q2.toNat ∧
          ∀ d ∈ k1.ds, d < 2 ^ 32⌝ ∗
        (memRegion q (a1.toNat - q.toNat) ∗ IbList a1 (k1.ds.map (BitVec.ofNat 32)) ∗
          memRegion (a1 + BitVec.ofNat 64 (4 * k1.ds.length)) (q2.toNat - a1.toNat - 4 * k1.ds.length) ∗
          keySegs kw ks q2 q') := rfl

/-- **The ds lists out of the segments**, with the room cursors handed out. -/
theorem keySegs_split [XHost] : ∀ (kw : List (BitVec 64)) (ks : List ClassKey) (q q' : BitVec 64),
    kw.length = 3 * ks.length →
      keySegs kw ks q q' ⊢ ∃∗ qs : List (BitVec 64), dsOwn kw ks ∗ keyPads kw ks qs q q'
  | [], [], _, _, _ => by
      refine entails_trans ?_ (sepExists_intro ([] : List (BitVec 64)))
      show keySegs [] [] _ _ ⊢ dsOwn [] [] ∗ keyPads [] [] [] _ _
      simp only [keySegs, dsOwn, keyPads, emp_sepConj]
      exact entails_refl _
  | [], _ :: _, _, _, h => by simp only [List.length_cons, List.length_nil] at h; omega
  | _ :: _, [], _, _, h => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_], _ :: _, _, _, h => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_, _], _ :: _, _, _, h => by simp only [List.length_cons, List.length_nil] at h; omega
  | w1 :: a1 :: n1 :: kw, k1 :: ks, q, q', h => by
      have ih := keySegs_split kw ks
      simp only [List.length_cons, Nat.mul_add, Nat.mul_one] at h
      have h' : kw.length = 3 * ks.length := by omega
      rw [keySegs_cons]
      refine sepExists_elim fun q2 => ?_
      refine pure_elim fun hp => ?_
      refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (ih q2 q' h')))) ?_
      rw [sepConj_sepExists, sepConj_sepExists, sepConj_sepExists]
      refine sepExists_elim fun qs => ?_
      refine entails_trans ?_ (sepExists_intro (q2 :: qs))
      show _ ⊢ dsOwn (w1 :: a1 :: n1 :: kw) (k1 :: ks) ∗ keyPads (w1 :: a1 :: n1 :: kw) (k1 :: ks)
        (q2 :: qs) q q'
      simp only [dsOwn, keyPads]
      refine entails_trans ?_ (sepConj_mono_right (pure_intro hp))
      xent

/-- **The ds lists back into the segments**, with the cursors the split handed out. -/
theorem keySegs_join [XHost] : ∀ (kw : List (BitVec 64)) (ks : List ClassKey)
    (qs : List (BitVec 64)) (q q' : BitVec 64), kw.length = 3 * ks.length →
      (dsOwn kw ks ∗ keyPads kw ks qs q q') ⊢ keySegs kw ks q q'
  | [], [], _, _, _, _ => by
      show dsOwn [] [] ∗ keyPads [] [] _ _ _ ⊢ keySegs [] [] _ _
      simp only [keySegs, dsOwn, keyPads, emp_sepConj]
      exact entails_refl _
  | [], _ :: _, _, _, _, h => by simp only [List.length_cons, List.length_nil] at h; omega
  | _ :: _, [], _, _, _, h => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_], _ :: _, _, _, _, h => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_, _], _ :: _, _, _, _, h => by simp only [List.length_cons, List.length_nil] at h; omega
  | _ :: _ :: _ :: _, _ :: _, [], _, _, _ => by
      show _ ∗ keyPads _ _ [] _ _ ⊢ _
      simp only [keyPads, sepConj_pure_false]
      exact fun _ hf => hf.2.elim
  | w1 :: a1 :: n1 :: kw, k1 :: ks, q2 :: qs, q, q', h => by
      have ih := keySegs_join kw ks qs
      simp only [List.length_cons, Nat.mul_add, Nat.mul_one] at h
      have h' : kw.length = 3 * ks.length := by omega
      show dsOwn (w1 :: a1 :: n1 :: kw) (k1 :: ks) ∗ keyPads (w1 :: a1 :: n1 :: kw) (k1 :: ks)
        (q2 :: qs) q q' ⊢ _
      simp only [dsOwn, keyPads]
      rw [sepConj_pure_left_comm]
      refine pure_elim fun hp => ?_
      rw [keySegs_cons]
      refine entails_trans ?_ (sepExists_intro q2)
      refine entails_trans ?_ (pure_intro hp)
      refine entails_trans (show _ ⊢ (memRegion q (a1.toNat - q.toNat) ∗
          IbList a1 (k1.ds.map (BitVec.ofNat 32)) ∗
          memRegion (a1 + BitVec.ofNat 64 (4 * k1.ds.length))
            (q2.toNat - a1.toNat - 4 * k1.ds.length)) ∗ (dsOwn kw ks ∗ keyPads kw ks qs q2 q')
        from by xent) ?_
      refine entails_trans (sepConj_mono (entails_refl _) (ih q2 q' h')) ?_
      xent

/-- **The split with the cursors kept inside the padding**: the call's frame is fixed before the cursors are
known, so the existential stays on the padding's side, where the frame can hold it and give it back. -/
theorem keySegs_split' [XHost] (kw : List (BitVec 64)) (ks : List ClassKey) (q q' : BitVec 64)
    (h : kw.length = 3 * ks.length) :
    keySegs kw ks q q' ⊢ dsOwn kw ks ∗ (∃∗ qs : List (BitVec 64), keyPads kw ks qs q q') := by
  refine entails_trans (keySegs_split kw ks q q' h) (sepExists_elim fun qs => ?_)
  exact sepConj_mono_right (sepExists_intro (P := fun qs => keyPads kw ks qs q q') qs)

/-- The join in the same form. -/
theorem keySegs_join' [XHost] (kw : List (BitVec 64)) (ks : List ClassKey) (q q' : BitVec 64)
    (h : kw.length = 3 * ks.length) :
    (dsOwn kw ks ∗ (∃∗ qs : List (BitVec 64), keyPads kw ks qs q q')) ⊢ keySegs kw ks q q' := by
  rw [sepConj_sepExists]
  exact sepExists_elim fun qs => keySegs_join kw ks qs q q' h

/-- **The split as an EQUATION**, so that it can be rewritten anywhere inside a `∗`-tree: the two
entailments hold, and a `SepProp` is its set of heaps. Without this
the split could only be applied through as many `sepConj_mono_right`s as the assertion is deep. -/
theorem keySegs_eq [XHost] (kw : List (BitVec 64)) (ks : List ClassKey) (q q' : BitVec 64)
    (h : kw.length = 3 * ks.length) :
    keySegs kw ks q q' = dsOwn kw ks ∗ (∃∗ qs : List (BitVec 64), keyPads kw ks qs q q') := by
  ext hp
  exact ⟨fun hh => keySegs_split' kw ks q q' h hp hh, fun hh => keySegs_join' kw ks q q' h hp hh⟩

/-- **The ds lists are lent read-only** (the lists are u32 cells; `lends_words32`). -/
theorem lends_dsOwn [XHost] : ∀ (kw : List (BitVec 64)) (ks : List ClassKey),
    Lends (dsOwn kw ks) (dsRO kw ks)
  | [], _ => Lends.emp
  | _ :: [], _ => Lends.emp
  | _ :: _ :: [], _ => Lends.emp
  | _ :: _ :: _ :: _, [] => Lends.emp
  | _ :: a :: _ :: kw, k :: ks => by
      show Lends (IbList a (k.ds.map (BitVec.ofNat 32)) ∗ dsOwn kw ks)
        (ConLecheX86.Prove.F9.pointsToWords32RO a (k.ds.map (BitVec.ofNat 32)) ∗ dsRO kw ks)
      exact Lends.sepConj (lends_words32 a (k.ds.map (BitVec.ofNat 32))) (lends_dsOwn kw ks)

/-- A ds list's u32 cells read back as the handles themselves (each `d < 2 ^ 32`). -/
theorem u32s_toNat : ∀ (ds : List Nat), (∀ d ∈ ds, d < 2 ^ 32) →
    (ds.map (BitVec.ofNat 32)).map BitVec.toNat = ds
  | [], _ => rfl
  | d :: ds, h => by
      simp only [List.map_cons, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (h d (by simp)), u32s_toNat ds (fun x hx => h x (by simp [hx]))]

/-- What the callee's view of a ds list needs besides the cells: the handles fit in u32 and the list is
readable. Both come from the segments' own pure part and the room's write permission. -/
def dsFacts [XHost] : List (BitVec 64) → List ClassKey → Prop
  | _ :: a :: _ :: kw, k :: ks =>
      ((∀ d ∈ k.ds, d < 2 ^ 32) ∧ RdOK a (4 * k.ds.length)) ∧ dsFacts kw ks
  | _, _ => True

/-- **The lent lists are the callee's `keyDsRO`.** -/
theorem dsRO_keyDsRO [XHost] : ∀ (kw : List (BitVec 64)) (ks : List ClassKey),
    dsFacts kw ks → dsRO kw ks ⊢ keyDsRO kw ks
  | [], _, _ => entails_refl _
  | _ :: [], _, _ => entails_refl _
  | _ :: _ :: [], _, _ => entails_refl _
  | _ :: _ :: _ :: _, [], _ => entails_refl _
  | _ :: a :: _ :: kw, k :: ks, hf => by
      have hf' : ((∀ d ∈ k.ds, d < 2 ^ 32) ∧ RdOK a (4 * k.ds.length)) ∧ dsFacts kw ks := hf
      have hrd : RdOK a (4 * (k.ds.map (BitVec.ofNat 32)).length) := by
        simpa using hf'.1.2
      show ConLecheX86.Prove.F9.pointsToWords32RO a (k.ds.map (BitVec.ofNat 32)) ∗ dsRO kw ks
        ⊢ HsRO a k.ds ∗ keyDsRO kw ks
      refine sepConj_mono ?_ (dsRO_keyDsRO kw ks hf'.2)
      unfold HsRO
      refine entails_trans ?_ (sepExists_intro (k.ds.map (BitVec.ofNat 32)))
      exact pure_intro ⟨u32s_toNat k.ds hf'.1.1, hrd⟩

/-- A made TMAJ's lists hold no read-only cell. -/
theorem noRO_MajRest [XHost] (ar : G4T.IbTargetMajorOf.Args) (v : TargetMajor)
    (tm : List (BitVec 64)) (r rt' : BitVec 64) :
    SepProp.NoRO (G4T.IbTargetMajorOf.MajRest ar v tm r rt') := by
  unfold G4T.IbTargetMajorOf.MajRest
  cases v.member with
  | some t => exact SepProp.NoRO.pure _
  | none =>
    refine SepProp.NoRO.sepExists fun avs => SepProp.NoRO.sepExists fun c =>
      SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (SepProp.NoRO.sepConj (words32_noRO _ _) ?_)
    unfold Nest.CtsOut
    exact SepProp.NoRO.sepExists fun cw => SepProp.NoRO.sepConj (SepProp.NoRO.pure _)
      (SepProp.NoRO.sepConj (SepProp.NoRO.memRegion _ _)
        (SepProp.NoRO.sepConj (SepProp.NoRO.pointsToWords64 _ _) (SepProp.NoRO.memRegion _ _)))

/-- The room's segments of the majors' answer hold no read-only cell. -/
theorem noRO_majSegs [XHost] (x : MjA) : ∀ (vs : List TargetMajor) (tms : List (List (BitVec 64)))
    (r r' : BitVec 64), SepProp.NoRO (majSegs x vs tms r r')
  | [], [], _, _ => SepProp.NoRO.pure _
  | [], _ :: _, _, _ => SepProp.NoRO.pure _
  | _ :: _, [], _, _ => SepProp.NoRO.pure _
  | _ :: vs, _ :: tms, _, r' =>
      SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun q2 =>
        SepProp.NoRO.sepConj (SepProp.NoRO.pure _)
          (SepProp.NoRO.sepConj (SepProp.NoRO.pointsToWords64 _ _)
            (SepProp.NoRO.sepConj (noRO_MajRest _ _ _ _ _)
              (SepProp.NoRO.sepConj (SepProp.NoRO.memRegion _ _) (noRO_majSegs x vs tms q2 r'))))

/-- **`ib_class_majors`' answer holds no read-only cell** (`hout` of the lending call rule). -/
theorem noRO_mjOut [XHost] (x : MjA) (v : List TargetMajor) (s : MachineData) (rt rt' : BitVec 64) :
    SepProp.NoRO (mjOut x v s rt rt') := by
  unfold mjOut
  exact SepProp.NoRO.sepExists fun tms => SepProp.NoRO.sepConj (SepProp.NoRO.pure _)
    (SepProp.NoRO.sepConj (SepProp.NoRO.pointsToWords64 _ _) (noRO_majSegs x v tms rt rt'))

/-- **The segments' shape facts**, as a list fact: `TmOK` of every made TMAJ against its words, and the two
lists' lengths. Read off any heap the segments hold. -/
theorem tmOK_of_majSegs [XHost] (x : MjA) : ∀ (vs : List TargetMajor) (tms : List (List (BitVec 64)))
    (r r' : BitVec 64) (hp : Heap), (majSegs x vs tms r r').holds hp →
    vs.length = tms.length ∧ ∀ (i : Nat) (hi : i < vs.length), TmOK vs[i] (tms.getD i [])
  | [], [], _, _, _, _ => ⟨rfl, fun i hi => absurd hi (by simp)⟩
  | [], _ :: _, _, _, _, hh => absurd (false_of_pure_holds hh) id
  | _ :: _, [], _, _, _, hh => absurd (false_of_pure_holds hh) id
  | v :: vs, tm :: tms, r, r', hp, hh => by
      obtain ⟨q, hh⟩ := hh
      obtain ⟨q2, hh⟩ := hh
      have hpure := pure_of_holds hh
      obtain ⟨hp2, hh2⟩ := holds_right hh
      obtain ⟨hp3, hh3⟩ := holds_right hh2
      obtain ⟨hp4, hh4⟩ := holds_right hh3
      obtain ⟨hp5, hh5⟩ := holds_right hh4
      obtain ⟨hlen, hrest⟩ := tmOK_of_majSegs x vs tms q2 r' hp5 hh5
      refine ⟨by simp [hlen], fun i hi => ?_⟩
      match i, hi with
      | 0, _ => exact hpure.1
      | i + 1, hi =>
        have hi' : i < vs.length := by simpa using hi
        simpa using hrest i hi'

/-- `round8` of a multiple of eight is itself (the MS array's `64 * nCls` bytes need no rounding). -/
theorem round8_of_mod8 (n : Nat) (h : n % 8 = 0) : round8 n = n := by
  unfold round8
  omega

/-- A cons of the motive positions: position 0 when the head is a motive, then the tail's shifted by one. -/
theorem motPosOf_cons (a : ClassSlot) (sls : List ClassSlot) :
    Dread.motPosOf (a :: sls) =
      (match a with | .motive _ => [0] | _ => []) ++ (Dread.motPosOf sls).map (· + 1) := by
  unfold Dread.motPosOf
  rw [List.length_cons, List.range_succ_eq_map, List.filter_cons]
  have hmap : ∀ (f : Nat → Bool), ((List.range sls.length).map (· + 1)).filter f =
      ((List.range sls.length).filter (fun s => f (s + 1))).map (· + 1) := by
    intro f
    rw [List.filter_map]
    rfl
  cases a with
  | motive k =>
    simp only [List.getElem?_cons_zero]
    rw [hmap]
    simp only [List.cons_append, List.nil_append]
    congr 1
  | minor c cn ihs =>
    simp only [List.getElem?_cons_zero]
    rw [hmap]
    simp only [List.nil_append]
    congr 1

/-- A cons of the classes: the head's key when it is a motive, then the tail's. -/
theorem classes_cons (a : ClassSlot) (sls : List ClassSlot) :
    ClassRead.classes (a :: sls) =
      (match a with | .motive k => [k] | _ => []) ++ ClassRead.classes sls := by
  cases a <;> rfl

/-- **The motive positions and the classes have the same count.** -/
theorem motPos_length_eq : ∀ (sls : List ClassSlot),
    (Dread.motPosOf sls).length = (ClassRead.classes sls).length
  | [] => rfl
  | a :: sls => by
    have ih : (Dread.motPosOf sls).length = (ClassRead.classes sls).length := motPos_length_eq sls
    rw [motPosOf_cons, classes_cons]
    cases a <;> simp [ih]

end SlotAux

end ConLecheX86.Prove.F11.G4.Part144.Cbc
