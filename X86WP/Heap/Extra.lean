module

public import X86WP.Heap.Region

open Kraken.X64

@[expose] public section

namespace X86WP.Heap

open SepProp

export SepProp (sepConj_comm sepConj_assoc sepConj_left_comm emp_sepConj sepConj_emp sepConj_mono
  sepConj_mono_left sepConj_mono_right pure_sepConj satisfies_emp)

/-! ## The empty heap -/

namespace Heap

end Heap

/-! ## The definitions as equivalences -/

namespace SepProp

theorem satisfies_iff {P : SepProp} {m : Mem 64} :
    (m ⊨ P) ↔ ∃ h : Heap, P.holds h ∧ h.KMatches m := Iff.rfl

theorem holds_emp_iff {h : Heap} : (emp : SepProp).holds h ↔ h = Heap.empty := Iff.rfl

theorem holds_pure_iff {φ : Prop} {h : Heap} : (⌜φ⌝ : SepProp).holds h ↔ h = Heap.empty ∧ φ :=
  Iff.rfl

theorem holds_sepConj_iff {P Q : SepProp} {h : Heap} :
    (P ∗ Q).holds h ↔
      ∃ h₁ h₂ : Heap, h₁.Disjoint h₂ ∧ h = h₁.union h₂ ∧ P.holds h₁ ∧ Q.holds h₂ := Iff.rfl

theorem holds_sepExists_iff {α : Sort _} {P : α → SepProp} {h : Heap} :
    (sepExists P).holds h ↔ ∃ x, (P x).holds h := Iff.rfl

end SepProp

/-! ## Entailment -/

theorem Entails.refl (P : SepProp) : P ⊢ P := fun _ h => h

theorem Entails.trans {P Q R : SepProp} (h1 : P ⊢ Q) (h2 : Q ⊢ R) : P ⊢ R := fun h hp => h2 h (h1 h hp)

/-- Right commutativity of separating conjunction: `(P ∗ Q) ∗ R = (P ∗ R) ∗ Q`. -/
theorem sepConj_right_comm (P Q R : SepProp) : ((P ∗ Q) ∗ R) = ((P ∗ R) ∗ Q) := by
  rw [sepConj_assoc, sepConj_comm Q R, ← sepConj_assoc]

instance instAssociativeSepConj : Std.Associative SepProp.sepConj where
  assoc := sepConj_assoc

instance instCommutativeSepConj : Std.Commutative SepProp.sepConj where
  comm := sepConj_comm

instance : Std.Associative (α := SepProp) (· ∗ ·) := ⟨sepConj_assoc⟩

instance : Std.Commutative (α := SepProp) (· ∗ ·) := ⟨sepConj_comm⟩

instance instLawfulIdentitySepConj : Std.LawfulIdentity SepProp.sepConj SepProp.emp where
  left_id := emp_sepConj
  right_id := sepConj_emp

theorem Entails.of_eq {P Q : SepProp} (heq : P = Q := by ac_rfl) : P ⊢ Q :=
  heq ▸ Entails.refl P

@[simp]
theorem pure_true : (⌜True⌝ : SepProp) = SepProp.emp := by
  ext h
  simp [SepProp.pure, SepProp.emp]

theorem sepConj_pure (P : SepProp) (φ : Prop) : (P ∗ ⌜φ⌝) = ⟨fun h => P.holds h ∧ φ⟩ := by
  rw [sepConj_comm, pure_sepConj]
  ext h
  exact And.comm

universe u

theorem Entails.sepExists_intro {α : Sort u} {P : α → SepProp} (x : α) :
    P x ⊢ (∃∗ y, P y) :=
  fun _ hx => ⟨x, hx⟩

theorem Entails.sepExists_right {α : Sort u} {P : SepProp} {Q : α → SepProp}
    (x : α) (h : P ⊢ Q x) : P ⊢ (∃∗ y, Q y) :=
  fun hp hP => ⟨x, h hp hP⟩

theorem Entails.sepExists_elim {α : Sort u} {P : α → SepProp} {Q : SepProp}
    (h : ∀ x, P x ⊢ Q) : (∃∗ x, P x) ⊢ Q :=
  fun hp ⟨x, hx⟩ => h x hp hx

@[simp]
theorem sepExists_sepConj_left {α : Sort u} (P : α → SepProp) (Q : SepProp) :
    ((∃∗ x, P x) ∗ Q) = (∃∗ x, P x ∗ Q) :=
  SepProp.sepExists_sepConj P Q

@[simp]
theorem sepExists_sepConj_right {α : Sort u} (P : SepProp) (Q : α → SepProp) :
    (P ∗ (∃∗ x, Q x)) = (∃∗ x, P ∗ Q x) :=
  SepProp.sepConj_sepExists P Q

theorem Entails.pure_left {φ : Prop} {P Q : SepProp} (h : φ → (P ⊢ Q)) :
    (⌜φ⌝ ∗ P) ⊢ Q := by
  intro hp hP
  rw [pure_sepConj] at hP
  exact h hP.1 hp hP.2

theorem Entails.pure_left_only {φ : Prop} {Q : SepProp} (h : φ → (SepProp.emp ⊢ Q)) :
    ⌜φ⌝ ⊢ Q := by
  intro hp hh
  obtain ⟨he, hφ⟩ := hh
  exact h hφ hp he

theorem Entails.pure_right {φ : Prop} {P Q : SepProp} (hφ : φ) (h : P ⊢ Q) :
    P ⊢ (⌜φ⌝ ∗ Q) := by
  intro hp hP
  rw [pure_sepConj]
  exact ⟨hφ, h hp hP⟩

theorem Entails.pure_right_only {φ : Prop} {P : SepProp} (hφ : φ) (h : P ⊢ SepProp.emp) :
    P ⊢ ⌜φ⌝ :=
  fun hp hP => ⟨h hp hP, hφ⟩

/-! ## Pure facts -/

theorem pure_true_sepConj (P : SepProp) : (⌜True⌝ : SepProp) ∗ P = P := by
  rw [pure_true, emp_sepConj]

theorem sepConj_pure_true (P : SepProp) : P ∗ (⌜True⌝ : SepProp) = P := by
  rw [pure_true, sepConj_emp]

theorem pure_sepConj_of_true {φ : Prop} (h : φ) (P : SepProp) : (⌜φ⌝ ∗ P) = P := by
  rw [pure_sepConj]; ext hp; exact ⟨fun ⟨_, b⟩ => b, fun b => ⟨h, b⟩⟩

theorem pure_false_sepConj (P : SepProp) : (⌜False⌝ : SepProp) ∗ P = (⌜False⌝ : SepProp) := by
  rw [pure_sepConj]; ext h
  simp [SepProp.pure]

theorem sepConj_pure_false (P : SepProp) : P ∗ (⌜False⌝ : SepProp) = (⌜False⌝ : SepProp) := by
  rw [sepConj_comm, pure_false_sepConj]

@[simp]
theorem pure_sepConj_pure (φ ψ : Prop) :
    ((⌜φ⌝ : SepProp) ∗ ⌜ψ⌝) = ⌜φ ∧ ψ⌝ := by
  rw [pure_sepConj]
  ext h
  simp only [SepProp.pure]
  exact ⟨fun ⟨hφ, h0, hψ⟩ => ⟨h0, hφ, hψ⟩, fun ⟨h0, hφ, hψ⟩ => ⟨hφ, h0, hψ⟩⟩

@[simp]
theorem pure_sepConj_pure_assoc (φ ψ : Prop) (Q : SepProp) :
    ((⌜φ⌝ : SepProp) ∗ (⌜ψ⌝ ∗ Q)) = ⌜φ ∧ ψ⌝ ∗ Q := by
  rw [← sepConj_assoc, pure_sepConj_pure]

theorem sepConj_pure_left_comm (P : SepProp) (φ : Prop) (Q : SepProp) :
    P ∗ (⌜φ⌝ ∗ Q) = ⌜φ⌝ ∗ (P ∗ Q) :=
  sepConj_left_comm P ⌜φ⌝ Q

/-! ## Byte lists and word lists -/

@[simp]
theorem pointsToBytes_nil (a : BitVec 64) : (a ↦ₛ []) = emp := rfl

@[simp]
theorem pointsToBytes_cons (a : BitVec 64) (b : BitVec 8) (bs : List (BitVec 8)) :
    (a ↦ₛ (b :: bs)) = ((a ↦₈ b) ∗ ((a + 1#64) ↦ₛ bs)) := rfl

@[simp]
theorem pointsToWords64_nil (a : BitVec 64) : (a ↦₆₄* []) = emp := by rfl

@[simp]
theorem pointsToWords64_cons (a : BitVec 64) (w : BitVec 64) (ws : List (BitVec 64)) :
    (a ↦₆₄* (w :: ws)) = ((a ↦₆₄ w) ∗ ((a + 8#64) ↦₆₄* ws)) := by rfl

@[simp]
theorem pointsToBytesRO_nil (a : BitVec 64) : (a ↦ᵣ []) = emp := rfl

@[simp]
theorem pointsToBytesRO_cons (a : BitVec 64) (b : BitVec 8) (bs : List (BitVec 8)) :
    (a ↦ᵣ (b :: bs)) = ((a ↦₈ᵣ b) ∗ ((a + 1#64) ↦ᵣ bs)) := rfl

@[simp]
theorem pointsToWords64RO_nil (a : BitVec 64) : (a ↦₆₄ᵣ* []) = emp := by rfl

@[simp]
theorem pointsToWords64RO_cons (a : BitVec 64) (w : BitVec 64) (ws : List (BitVec 64)) :
    (a ↦₆₄ᵣ* (w :: ws)) = ((a ↦₆₄ᵣ w) ∗ ((a + 8#64) ↦₆₄ᵣ* ws)) := by rfl

theorem pointsToBytes_append (a : BitVec 64) (xs ys : List (BitVec 8)) :
    (a ↦ₛ (xs ++ ys)) = (a ↦ₛ xs) ∗ ((a + BitVec.ofNat 64 xs.length) ↦ₛ ys) := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append, pointsToBytes_cons, pointsToBytes_cons, ih, sepConj_assoc]
    have e : a + 1#64 + BitVec.ofNat 64 xs.length = a + BitVec.ofNat 64 (x :: xs).length := by
      simp only [List.length_cons]; rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_comm]
    rw [e]

theorem pointsToBytesRO_append (a : BitVec 64) (xs ys : List (BitVec 8)) :
    (a ↦ᵣ (xs ++ ys)) = (a ↦ᵣ xs) ∗ ((a + BitVec.ofNat 64 xs.length) ↦ᵣ ys) := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append, pointsToBytesRO_cons, pointsToBytesRO_cons, ih, sepConj_assoc]
    have e : a + 1#64 + BitVec.ofNat 64 xs.length = a + BitVec.ofNat 64 (x :: xs).length := by
      simp only [List.length_cons]; rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_comm]
    rw [e]

theorem memRegion_eq_exists_bytes (a : BitVec 64) (n : Nat) (h : n ≤ 2 ^ 64) :
    memRegion a n = ∃∗ bs, ⌜bs.length = n⌝ ∗ (a ↦ₛ bs) :=
  memRegion_eq_bytes h

@[simp]
theorem pointsToBytes_singleton (a : BitVec 64) (b : BitVec 8) :
    (a ↦ₛ [b]) = (a ↦₈ b) := by
  rw [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp]

@[simp]
theorem pointsToBytesRO_singleton (a : BitVec 64) (b : BitVec 8) :
    (a ↦ᵣ [b]) = (a ↦₈ᵣ b) := by
  rw [pointsToBytesRO_cons, pointsToBytesRO_nil, sepConj_emp]

/-- Unpack a 64-bit word into its 8 little-endian bytes. -/
def unpack64 (v : BitVec 64) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
   v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]

@[simp]
theorem unpack64_length (v : BitVec 64) : (unpack64 v).length = 8 := rfl

theorem pointsTo64_eq_pointsToBytes (a : BitVec 64) (v : BitVec 64) :
    (a ↦₆₄ v) = (a ↦ₛ unpack64 v) :=
  pointsTo64_eq a v

theorem pointsTo64RO_eq_pointsToBytesRO (a : BitVec 64) (v : BitVec 64) :
    (a ↦₆₄ᵣ v) = (a ↦ᵣ unpack64 v) :=
  pointsTo64RO_eq a v

/-- Unpack a 32-bit word into its 4 little-endian bytes. -/
def unpack32 (w : BitVec 32) : List (BitVec 8) :=
  [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]

@[simp]
theorem unpack32_length (w : BitVec 32) : (unpack32 w).length = 4 := rfl

theorem pointsTo32_eq_pointsToBytes (a : BitVec 64) (w : BitVec 32) :
    (a ↦₃₂ w) = (a ↦ₛ unpack32 w) :=
  pointsTo32_eq a w

theorem pointsTo32RO_eq_pointsToBytesRO (a : BitVec 64) (w : BitVec 32) :
    (a ↦₃₂ᵣ w) = (a ↦ᵣ unpack32 w) :=
  pointsTo32RO_eq a w

/-- Unpack a 16-bit halfword into its 2 little-endian bytes. -/
def unpack16 (w : BitVec 16) : List (BitVec 8) :=
  [w.extractLsb' 0 8, w.extractLsb' 8 8]

@[simp]
theorem unpack16_length (w : BitVec 16) : (unpack16 w).length = 2 := rfl

theorem pointsTo16_eq_pointsToBytes (a : BitVec 64) (w : BitVec 16) :
    (a ↦₁₆ w) = (a ↦ₛ unpack16 w) :=
  pointsTo16_eq a w

/-! ## Packing bytes into words -/

private theorem extractLsb'_zero_append {n : Nat} (x : BitVec n) (b : BitVec 8) :
    (x ++ b).extractLsb' 0 8 = b := by
  ext i hi
  simp [BitVec.getElem_extractLsb', BitVec.getLsbD_append, hi]

private theorem extractLsb'_add_eight_append {n : Nat} (x : BitVec n) (b : BitVec 8) (k : Nat) :
    (x ++ b).extractLsb' (k + 8) 8 = x.extractLsb' k 8 := by
  ext i hi
  have hlt : ¬(k + 8 + i < 8) := by omega
  have hsub : k + 8 + i - 8 = k + i := by omega
  simp [BitVec.getElem_extractLsb', BitVec.getLsbD_append, hlt, hsub]

private theorem extractLsb'_8_append {n : Nat} (x : BitVec n) (b : BitVec 8) :
    (x ++ b).extractLsb' 8 8 = x.extractLsb' 0 8 :=
  extractLsb'_add_eight_append x b 0

private theorem extractLsb'_16_append {n : Nat} (x : BitVec n) (b : BitVec 8) :
    (x ++ b).extractLsb' 16 8 = x.extractLsb' 8 8 :=
  extractLsb'_add_eight_append x b 8

private theorem extractLsb'_24_append {n : Nat} (x : BitVec n) (b : BitVec 8) :
    (x ++ b).extractLsb' 24 8 = x.extractLsb' 16 8 :=
  extractLsb'_add_eight_append x b 16

private theorem extractLsb'_self_eight (b : BitVec 8) :
    b.extractLsb' 0 8 = b := by
  simp

theorem unpack32_pack32 (b0 b1 b2 b3 : BitVec 8) :
    unpack32 (b3 ++ b2 ++ b1 ++ b0) = [b0, b1, b2, b3] := by
  simp only [unpack32, extractLsb'_24_append, extractLsb'_16_append, extractLsb'_8_append,
    extractLsb'_zero_append, extractLsb'_self_eight]

theorem pointsToBytes4_eq_pointsTo32 (a : BitVec 64) (b0 b1 b2 b3 : BitVec 8) :
    (a ↦ₛ [b0, b1, b2, b3]) = (a ↦₃₂ (b3 ++ b2 ++ b1 ++ b0)) := by
  rw [pointsTo32_eq_pointsToBytes, unpack32_pack32]

/-! ## Regions of 0 and 8 bytes -/

theorem memRegion_zero (b : BitVec 64) : memRegion b 0 = SepProp.emp := by
  ext h
  rw [memRegion_holds (by decide)]
  constructor
  · rintro ⟨bs, hl, rfl⟩
    rw [List.length_eq_zero_iff.mp hl, Heap.bytesK_nil]; rfl
  · intro he
    exact ⟨[], rfl, by rw [Heap.bytesK_nil]; exact he⟩

/-- Every 8-byte list is the little-endian bytes of one 64-bit word (Kraken's `Int.toBytes_bmod_ofBytes`). -/
theorem bytesW_W64_surj (bs : List (BitVec 8)) (hl : bs.length = 8) :
    ∃ v : BitVec 64, bytesW .W64 v = bs := by
  refine ⟨BitVec.ofInt 64 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 8 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 64 = 256 ^ 8 by decide, hb]
  simp [List.map_map, Function.comp_def]

theorem memRegion_eight (a : BitVec 64) : memRegion a 8 = (∃∗ v : BitVec 64, a ↦₆₄ v) := by
  rw [memRegion_eq_bytes (by decide)]
  ext h
  constructor
  · rintro ⟨bs, hb⟩
    dsimp only at hb
    rw [pure_sepConj] at hb
    obtain ⟨v, hv⟩ := bytesW_W64_surj bs hb.1
    refine ⟨v, ?_⟩
    show (a ↦₆₄ v).holds h
    have e : (a ↦₆₄ v) = (a ↦ₛ bytesW .W64 v) := ptsW_eq .W64 a v
    rw [e, hv]; exact hb.2
  · rintro ⟨v, hv⟩
    refine ⟨bytesW .W64 v, ?_⟩
    dsimp only at hv ⊢
    rw [pure_sepConj]
    have e : (a ↦₆₄ v) = (a ↦ₛ bytesW .W64 v) := ptsW_eq .W64 a v
    rw [e] at hv
    exact ⟨bytesW_length .W64 v, hv⟩

/-! ## The stack -/

/-- `k` consecutive owned 8-byte cells starting at `a`. -/
def cells (a : BitVec 64) : Nat → SepProp
  | 0 => emp
  | k + 1 => ∃∗ v : BitVec 64, (a ↦₆₄ v) ∗ cells (a + 8#64) k

theorem cells_zero (a : BitVec 64) : cells a 0 = emp := rfl

theorem cells_succ (a : BitVec 64) (k : Nat) :
    cells a (k + 1) = ∃∗ v : BitVec 64, (a ↦₆₄ v) ∗ cells (a + 8#64) k := rfl

/-- Split `cells a (m + n)` into `cells a m ∗ cells (a + 8 * m) n`. -/
theorem cells_split (a : BitVec 64) (m n : Nat) :
    cells a (m + n) = cells a m ∗ cells (a + BitVec.ofNat 64 (8 * m)) n := by
  induction m generalizing a with
  | zero =>
    simp only [Nat.zero_add, cells_zero, emp_sepConj, Nat.mul_zero, BitVec.add_zero]
  | succ m ih =>
    rw [Nat.succ_add, cells_succ, cells_succ, ih (a + 8#64)]
    simp only [sepExists_sepConj_left]
    congr 1; funext v
    rw [sepConj_assoc]
    congr 2
    have : a + 8#64 + BitVec.ofNat 64 (8 * m) = a + BitVec.ofNat 64 (8 * (m + 1)) := by
      rw [show 8 * (m + 1) = 8 + 8 * m by omega, BitVec.ofNat_add, BitVec.add_assoc]
    rw [this]

theorem memRegion_cells (a : BitVec 64) (k : Nat) (h : 8 * k ≤ 2 ^ 64) :
    memRegion a (8 * k) = cells a k := by
  induction k generalizing a with
  | zero => exact memRegion_zero a
  | succ k ih =>
    rw [show 8 * (k + 1) = 8 + 8 * k by omega, memRegion_split a 8 (8 * k) (by omega),
      memRegion_eight, ih _ (by omega), cells_succ, sepExists_sepConj_left]

namespace SepProp.NoRO

@[simp]
theorem emp : SepProp.NoRO SepProp.emp := by
  intro h hp a b; rw [SepProp.holds_emp_iff] at hp; subst hp; simp [Heap.empty]

@[simp]
theorem pure (φ : Prop) : SepProp.NoRO ⌜φ⌝ := by
  intro h hp a b; obtain ⟨rfl, _⟩ := SepProp.holds_pure_iff.1 hp; simp [Heap.empty]

@[simp]
theorem pointsTo8 (x : BitVec 64) (v : BitVec 8) : SepProp.NoRO (x ↦₈ v) := by
  intro h hp a b; change h = Heap.singleton x v at hp; subst hp
  simp only [Heap.singleton]; split <;> simp

@[simp]
theorem sepConj {P Q : SepProp} (hP : SepProp.NoRO P) (hQ : SepProp.NoRO Q) :
    SepProp.NoRO (P ∗ Q) := by
  intro h hp a b; obtain ⟨h1, h2, _, rfl, hp1, hp2⟩ := SepProp.holds_sepConj_iff.1 hp
  simp only [Heap.union_phys]
  cases h1a : h1.phys a with
  | none => simpa using hQ h2 hp2 a b
  | some c =>
    simp only [Option.some_or]
    intro heq; injection heq with hc; subst hc
    exact hP h1 hp1 a b h1a

@[simp]
theorem pointsTo16 (x : BitVec 64) (v : BitVec 16) : SepProp.NoRO (x ↦₁₆ v) := by
  unfold X86WP.Heap.pointsTo16; exact sepConj (pointsTo8 _ _) (pointsTo8 _ _)

@[simp]
theorem pointsTo32 (x : BitVec 64) (v : BitVec 32) : SepProp.NoRO (x ↦₃₂ v) := by
  unfold X86WP.Heap.pointsTo32
  exact sepConj (pointsTo8 _ _) (sepConj (pointsTo8 _ _) (sepConj (pointsTo8 _ _) (pointsTo8 _ _)))

@[simp]
theorem pointsTo64 (x : BitVec 64) (v : BitVec 64) : SepProp.NoRO (x ↦₆₄ v) := by
  unfold X86WP.Heap.pointsTo64
  exact sepConj (pointsTo8 _ _) (sepConj (pointsTo8 _ _) (sepConj (pointsTo8 _ _)
    (sepConj (pointsTo8 _ _) (sepConj (pointsTo8 _ _) (sepConj (pointsTo8 _ _)
      (sepConj (pointsTo8 _ _) (pointsTo8 _ _)))))))

@[simp]
theorem pointsTo128 (x : BitVec 64) (v : BitVec 128) : SepProp.NoRO (x ↦₁₂₈ v) := by
  unfold X86WP.Heap.pointsTo128; exact sepConj (pointsTo64 _ _) (pointsTo64 _ _)

@[simp]
theorem pointsToBytes (x : BitVec 64) (bs : List (BitVec 8)) : SepProp.NoRO (x ↦ₛ bs) := by
  induction bs generalizing x with
  | nil => rw [pointsToBytes_nil]; exact emp
  | cons b bs ih => rw [pointsToBytes_cons]; exact sepConj (pointsTo8 _ _) (ih _)

@[simp]
theorem pointsToWords64 (x : BitVec 64) (ws : List (BitVec 64)) : SepProp.NoRO (x ↦₆₄* ws) := by
  induction ws generalizing x with
  | nil => rw [pointsToWords64_nil]; exact emp
  | cons w ws ih => rw [pointsToWords64_cons]; exact sepConj (pointsTo64 _ _) (ih _)

@[simp]
theorem regionBlock (base : BitVec 64) (len : Nat) (f : BitVec 64 → BitVec 8) :
    SepProp.NoRO (X86WP.Heap.regionBlock base len f) := by
  intro h hp a b; change h = regionHeap base len f at hp; subst hp
  simp only [regionHeap]; split <;> simp

@[simp]
theorem sepExists {α : Sort _} {P : α → SepProp} (hP : ∀ x, SepProp.NoRO (P x)) :
    SepProp.NoRO (∃∗ x, P x) := by
  intro h hp a b; obtain ⟨x, hx⟩ := SepProp.holds_sepExists_iff.1 hp; exact hP x h hx a b

@[simp]
theorem memRegion (base : BitVec 64) (len : Nat) : SepProp.NoRO (X86WP.Heap.memRegion base len) := by
  intro h hp a b; obtain ⟨f, hf⟩ := hp
  exact regionBlock base len f h hf a b

end SepProp.NoRO

/-- **A guarded stack area split at a frame** (rule library v2, `Mech.Contract.StackArea`): the area
`[lo, r)` is the frame of `n` bytes just below `r` beside the area `[lo, r - n)` left to a callee. -/
theorem memRegion_split_below {lo r : BitVec 64} {n : Nat} (hn : lo.toNat + n ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - BitVec.ofNat 64 n) n ∗ memRegion lo (r.toNat - n - lo.toNat) := by
  have hr := r.isLt
  have := memRegion_split lo (r.toNat - n - lo.toNat) n (by omega)
  rw [show r.toNat - n - lo.toNat + n = r.toNat - lo.toNat by omega] at this
  rw [this, sepConj_comm]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

end X86WP.Heap
