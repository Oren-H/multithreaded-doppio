import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Prove.Env.Halves
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons words32RO_append)

namespace ConLecheX86.F2.Prove.F11.Blk.RbTail
open_if_ns ConLecheX86.Prove.F11.Blk.RbTail ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

/-! ## Assertions of read-only cells only -/

/-- Every heap of `P` has read-only cells only and holds no mapping token. -/
def ZPureRO (P : SepProp) : Prop :=
  ∀ h : Heap, P.holds h → (∀ x c, h.phys x = some c → ∃ b, c = .ro b) ∧ ∀ x, h.mapped x = false

theorem ZPureRO.emp : ZPureRO SepProp.emp := by
  intro h hh
  have hh' : h = Heap.empty := hh
  subst hh'
  exact ⟨fun x c hc => by simp [Heap.empty] at hc, fun _ => rfl⟩

theorem ZPureRO.sepConj {P Q : SepProp} (hP : ZPureRO P) (hQ : ZPureRO Q) : ZPureRO (P ∗ Q) := by
  rintro h ⟨h1, h2, -, rfl, hh1, hh2⟩
  obtain ⟨hr1, hm1⟩ := hP h1 hh1
  obtain ⟨hr2, hm2⟩ := hQ h2 hh2
  refine ⟨fun x c hc => ?_, fun x => ?_⟩
  · rw [Heap.union_phys] at hc
    cases h1p : h1.phys x with
    | none =>
      rw [h1p] at hc
      exact hr2 x c hc
    | some c' =>
      rw [h1p] at hc
      have : c' = c := Option.some.inj hc
      exact this ▸ hr1 x c' h1p
  · show (h1.mapped x || h2.mapped x) = false
    rw [hm1 x, hm2 x]; rfl

theorem ZPureRO.pointsTo8RO (a : BitVec 64) (b : BitVec 8) : ZPureRO (a ↦₈ᵣ b) := by
  intro h hh
  have hh' : h = Heap.singletonRO a b := hh
  subst hh'
  refine ⟨fun x c hc => ?_, fun _ => rfl⟩
  by_cases hx : x = a
  · rw [show (Heap.singletonRO a b).phys x = some (HeapCell.ro b) by simp [Heap.singletonRO, hx]] at hc
    exact ⟨b, (Option.some.inj hc).symm⟩
  · rw [show (Heap.singletonRO a b).phys x = none by simp [Heap.singletonRO, hx]] at hc
    simp at hc

theorem ZPureRO.bytesRO (a : BitVec 64) (bs : List (BitVec 8)) : ZPureRO (a ↦ᵣ bs) := by
  induction bs generalizing a with
  | nil => rw [pointsToBytesRO_nil]; exact ZPureRO.emp
  | cons b bs ih => rw [pointsToBytesRO_cons]; exact (ZPureRO.pointsTo8RO a b).sepConj (ih (a + 1#64))

theorem ZPureRO.pointsTo32RO (a : BitVec 64) (v : BitVec 32) : ZPureRO (a ↦₃₂ᵣ v) := by
  rw [pointsTo32RO_eq]; exact ZPureRO.bytesRO _ _

theorem ZPureRO.words32RO (a : BitVec 64) (vs : List (BitVec 32)) : ZPureRO (a ↦₃₂ᵣ* vs) := by
  induction vs generalizing a with
  | nil => rw [pointsToWords32RO_nil]; exact ZPureRO.emp
  | cons v vs ih =>
    rw [pointsToWords32RO_cons]; exact (ZPureRO.pointsTo32RO a v).sepConj (ih (a + 4#64))

/-! ## Sharing -/

/-- **Sharing a read-only part**: `P` holds every READ-ONLY part of itself BESIDE the whole of itself. The
part is named by `P ⊢ Q ∗ anyHeap`: what is left over of the copy is thrown away, and the whole of `P` stays,
so a call site keeps `P` in its frame and hands the callee its own copy of `Q`.

Only `Q` must be read-only, not `P`: the duplicated heap is the one `Q` holds, and that it sits inside `P`
is all that `P` contributes. `P` may therefore be the WHOLE memory assertion at a call (frame slots, the
arena, the room), which is what makes this usable with `wpS_conseq`: no factor of the goal has to be named. -/
theorem zRoShare {P Q : SepProp} (hQ : ZPureRO Q) (hs : P ⊢ Q ∗ anyHeap) : P ⊢ Q ∗ P := by
  intro h hh
  obtain ⟨h1, h2, -, heq, hQ1, -⟩ := hs h hh
  obtain ⟨hro, hm1⟩ := hQ h1 hQ1
  have hsub : ∀ x c, h1.phys x = some c → h.phys x = some c := by
    intro x c hc
    rw [heq, Heap.union_phys, hc]; rfl
  refine ⟨h1, h, ⟨fun x => ?_, fun x => Or.inl (hm1 x)⟩, ?_, hQ1, hh⟩
  · cases hc : h1.phys x with
    | none => exact Or.inl rfl
    | some c =>
      obtain ⟨b, rfl⟩ := hro x c hc
      exact Or.inr (Or.inr ⟨b, rfl, hsub x _ hc⟩)
  · refine Heap.ext (funext fun x => ?_) (funext fun x => ?_)
    · rw [Heap.union_phys]
      cases hc : h1.phys x with
      | none => rfl
      | some c => exact hsub x c hc
    · show h.mapped x = (h1.mapped x || h.mapped x)
      rw [hm1 x]; rfl

/-- `rb28`'s memory goal: two read-only parts of the memory, beside the whole of it. -/
theorem zRoShare2 {P Q1 Q2 : SepProp} (hQ1 : ZPureRO Q1) (hQ2 : ZPureRO Q2) (h1 : P ⊢ Q1 ∗ anyHeap)
    (h2 : P ⊢ Q2 ∗ anyHeap) : P ⊢ Q1 ∗ Q2 ∗ P :=
  entails_trans (zRoShare hQ1 h1) (sepConj_mono_right (zRoShare hQ2 h2))

/-- **A factor dropped from the memory.** -/
theorem zSatDrop {P Q : SepProp} {m : Mem 64} (h : m ⊨ Q ∗ P) : m ⊨ P := by
  obtain ⟨hh, hsp, hk⟩ := h
  obtain ⟨h1, h2, hd, heq, -, hP⟩ := hsp
  subst heq
  refine ⟨h2, hP, fun x c hc => hk x c ?_⟩
  rw [Heap.union_phys]
  cases hp : h1.phys x with
  | none => rw [hc]; rfl
  | some c' =>
    have hcc : some c' = some c := by
      rcases hd.1 x with h0 | h0 | ⟨b, hb1, hb2⟩
      · rw [hp] at h0; exact absurd h0 (Option.some_ne_none _)
      · rw [hc] at h0; exact absurd h0 (Option.some_ne_none _)
      · rw [hp] at hb1; rw [hc] at hb2; rw [hb1, hb2]
    show Option.or (some c') (h2.phys x) = some c
    rw [show Option.or (some c') (h2.phys x) = some c' from rfl]
    exact hcc

/-! ## A run of a read-only u32 array is a part of it -/

/-- The middle of three is a part. -/
theorem zSepMidAny (A B C : SepProp) : A ∗ (B ∗ C) ⊢ B ∗ anyHeap := by
  rw [← sepConj_assoc, sepConj_comm A B, sepConj_assoc]
  exact sepConj_mono_right (entails_anyHeap _)

/-- A run of a read-only u32 array is a part of it. -/
theorem zRoSub32 (a : BitVec 64) (pre sub post : List (BitVec 32)) :
    (a ↦₃₂ᵣ* (pre ++ sub ++ post)) ⊢
      ((a + BitVec.ofNat 64 (4 * pre.length)) ↦₃₂ᵣ* sub) ∗ anyHeap := by
  rw [List.append_assoc, words32RO_append, words32RO_append]
  exact zSepMidAny _ _ _

/-- The same by index: `n` cells from index `i`. -/
theorem zRoRun32 {a : BitVec 64} {vs : List (BitVec 32)} {i : Nat} (hi : i ≤ vs.length) (n : Nat) :
    (a ↦₃₂ᵣ* vs) ⊢ ((a + BitVec.ofNat 64 (4 * i)) ↦₃₂ᵣ* ((vs.drop i).take n)) ∗ anyHeap := by
  have hlen : (vs.take i).length = i := by rw [List.length_take]; omega
  have h := zRoSub32 a (vs.take i) ((vs.drop i).take n) ((vs.drop i).drop n)
  rw [hlen] at h
  have hsplit : vs.take i ++ (vs.drop i).take n ++ (vs.drop i).drop n = vs := by
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  rw [hsplit] at h
  exact h

/-! ## Addresses -/

/-- `BitVec.ofNat` splits over a sum (both sides reduce modulo `2 ^ 64`). -/
theorem zOfNatAdd (m n : Nat) :
    BitVec.ofNat 64 (m + n) = BitVec.ofNat 64 m + BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  first
  | exact Nat.add_mod m n _
  | omega

/-- The address of the cell run, as the frame's registers compute it. -/
theorem zAddrRun (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 (m + n) = a + BitVec.ofNat 64 m + BitVec.ofNat 64 n := by
  rw [zOfNatAdd, ← BitVec.add_assoc]

end ConLecheX86.F2.Prove.F11.Blk.RbTail
