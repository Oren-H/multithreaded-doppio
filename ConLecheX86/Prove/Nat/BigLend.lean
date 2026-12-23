import ConLecheX86.Prove.Nat.NatNode
import ConLecheX86.Prove.Nat.View
import ConLecheX86.Prove.Nat.Make
import ConLecheX86.Prove.Nat.Sub
import ConLecheX86.Prove.Nat.And
import ConLecheX86.Prove.Nat.Or
import ConLecheX86.Prove.Nat.Xor
import ConLecheX86.Prove.Nat.Cmp
import ConLecheX86.Prove.Nat.PowLimbs
import ConLecheX86.Prove.Nat.GcdLimbs
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.Prove.Store.HotLemmas
import ConLecheX86.Prove.Store.WordsAt

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Nat.Big

open ConLecheX86 ConLecheX86.Prove.Nat ConLecheX86.Pilot

set_option linter.unusedSectionVars false

/-! ## Lending a part of an owned word array -/

/-- A lend of `L ∗ J` is a lend of `L`: read-only cells may be left unused. -/
theorem lends_drop {O L J : SepProp} (h : Lends O (L ∗ J)) : Lends O L := by
  intro hh hO
  obtain ⟨h₁, h₂, hd, he, hp, hl, ⟨la, lb, _, hel, hLa, _⟩, hsub⟩ := h hh hO
  refine ⟨h₁, h₂, hd, he, hp, la, hLa, ⟨fun a c hc => hsub.cells a c ?_, ?_⟩⟩
  · rw [hel]; exact Lend.union_phys_left hc
  · funext a
    have e := congrFun hsub.mapped a
    rw [hel] at e
    simp only [Heap.union, Bool.or_eq_false_iff] at e
    exact e.1

theorem swap_mid (P Q R S : SepProp) : ((P ∗ Q) ∗ (R ∗ S)) = ((P ∗ R) ∗ (Q ∗ S)) := by
  rw [sepConj_assoc P Q (R ∗ S), sepConj_left_comm Q R S, ← sepConj_assoc P R (Q ∗ S)]

/-! ## A kernel on arena slices: the contract pulled back and lent -/

variable [XHost]

omit [XHost] in
theorem noRO_out (φ : List (BitVec 64) → Prop) (p : BitVec 64) :
    SepProp.NoRO (∃∗ o' : List (BitVec 64), ⌜φ o'⌝ ∗ (p ↦₆₄* o')) :=
  SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (SepProp.NoRO.pointsToWords64 _ _)

omit [XHost] in
theorem keep_last2 (φ : Prop) (A C : SepProp) : ⌜φ⌝ ∗ (A ∗ C) ⊢ (⌜φ⌝ ∗ C) ∗ anyHeap := by
  rw [sepConj_comm A C, ← sepConj_assoc]
  exact sepConj_mono_right (entails_anyHeap _)

/-! ## The kernels of `nat_big` on arena slices -/

/-! ## `nat_make` on a slice of the limb space (as SuccPred's `makeOwnC`) -/

omit [XHost] in
theorem noRO_words32 (a : BitVec 64) (vs : List (BitVec 32)) : SepProp.NoRO (a ↦₃₂* vs) := by
  induction vs generalizing a with
  | nil => rw [pointsToWords32_nil]; exact SepProp.NoRO.emp
  | cons v vs ih => rw [pointsToWords32_cons]; exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)

omit [XHost] in
theorem noRO_gen (S : BitVec 64) (g : GenImg) : SepProp.NoRO (GenCells S g) := by
  unfold GenCells
  repeat (first | exact SepProp.NoRO.pointsTo64 _ _ | exact SepProp.NoRO.pointsToWords64 _ _ |
    refine SepProp.NoRO.sepConj ?_ ?_)

/-! ## Pure facts -/

omit [XHost] in
/-- A value on at most `2^24` limbs passes con-leche's size limit. -/
theorem size_le {l : List (BitVec 64)} {v : Nat} (hv : natOfWords l = v) (hl : l.length ≤ 2 ^ 24) :
    ConLeche.Cached.natSizeBytes v ≤ Node.maxNat := by
  by_cases h0 : v = 0
  · subst h0
    simp [ConLeche.Cached.natSizeBytes, Node.maxNat, ConLeche.Cached.maxNatSizeDefault]
  have h1 := natOfWords_lt l
  rw [hv] at h1
  have h2 := (Nat.log2_lt h0).2 h1
  unfold ConLeche.Cached.natSizeBytes
  simp only [Node.maxNat, ConLeche.Cached.maxNatSizeDefault]
  have h3 : v.log2 / 64 < l.length := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [Nat.mul_comm]; exact h2
  omega

/-- The post of a callee whose contract hands back a pure fact and `P` (`viewC`). -/
theorem wpS_pure0 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F P : SepProp} {φ : Prop}
    (h : φ → X86WP.wpS p Q E s (SepProp.Satisfies (A ∗ (B ∗ (P ∗ F))))) :
    X86WP.wpS p Q E s (SepProp.Satisfies (A ∗ (B ∗ ((⌜φ⌝ ∗ P) ∗ F)))) := by
  intro m hm
  rw [sepConj_assoc (⌜φ⌝) P F, sepConj_left_comm B (⌜φ⌝) _, sepConj_left_comm A (⌜φ⌝) _] at hm
  obtain ⟨hφ, hm⟩ := sat_pure_out hm
  exact h hφ m hm

end ConLecheX86.Prove.Nat.Big
