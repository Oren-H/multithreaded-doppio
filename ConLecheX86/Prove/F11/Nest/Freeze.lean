import ConLecheX86.Prove.F11.NestState
import X86WP.Heap.Lend

open Kraken.X64

open X86WP X86WP.Heap SepProp

namespace ConLecheX86.Prove.F11.Nest

open ConLecheX86.Prove.F11

/-! ## Heap-level helpers -/

/-- The read-only image of a read-write singleton is the read-only singleton. -/
theorem roImage_singleton (a : BitVec 64) (b : BitVec 8) :
    Lend.roImage (Heap.singleton a b) = Heap.singletonRO a b := by
  apply Heap.ext
  · funext x
    have h1 : (Heap.singleton a b).phys x = if x = a then some (.rw b) else none := rfl
    have h2 : (Heap.singletonRO a b).phys x = if x = a then some (.ro b) else none := rfl
    rw [Lend.roImage_phys, h1, h2]
    by_cases hx : x = a <;> simp [hx]
  · rfl

/-- A heap of read-only byte cells with no mapping token is its own read-only image. -/
theorem roImage_eq_self {h : Heap} (hro : ∀ a c, h.phys a = some c → ∃ b, c = .ro b)
    (hm : h.mapped = fun _ => false) : Lend.roImage h = h := by
  apply Heap.ext
  · funext a
    cases ha : h.phys a with
    | none => exact Lend.roImage_of_none ha
    | some c =>
      obtain ⟨b, rfl⟩ := hro a c ha
      exact Lend.roImage_of_ro ha
  · exact hm.symm

/-! ## `Freezes` -/

/-- `P` can be frozen to `Q`: every heap of `P` is made of byte cells only (no mapping token) and its
read-only image is a heap of `Q`. -/
def Freezes (P Q : SepProp) : Prop :=
  ∀ h : Heap, P.holds h → h.mapped = (fun _ => false) ∧ Q.holds (X86WP.Heap.Lend.roImage h)

/-- **Freezing at a call site**: exclusive cells satisfying `P` may be presented as `Q`, the frame
untouched.  (`Heap.KMatches` constrains only the byte of a cell, so the read-only image is matched by the
same memory: `X86WP.Heap.Lend.sat_toRO`.) -/
theorem sat_freeze {P Q F : SepProp} {m : Mem 64} (hf : Freezes P Q) (hm : m ⊨ P ∗ F) : m ⊨ Q ∗ F := by
  obtain ⟨hp, hP, hs⟩ := Lend.sat_narrow hm
  have h2 := Lend.sat_toRO (Lend.Plain.of_mapped (hf hp hP).1) hs
  exact Satisfies.mono (sepConj_mono_left (Lend.exactly_le (hf hp hP).2)) h2

/-! ## Combinators -/

theorem Freezes.sepConj {P Q P' Q' : SepProp} (h : Freezes P Q) (h' : Freezes P' Q') :
    Freezes (P ∗ P') (Q ∗ Q') := by
  rintro hh ⟨h₁, h₂, hd, rfl, hP, hP'⟩
  obtain ⟨m₁, q₁⟩ := h h₁ hP
  obtain ⟨m₂, q₂⟩ := h' h₂ hP'
  refine ⟨?_, ?_⟩
  · funext a
    simp [congrFun m₁ a, congrFun m₂ a]
  · rw [Lend.roImage_union]
    exact ⟨Lend.roImage h₁, Lend.roImage h₂, Lend.roImage_disjoint hd, rfl, q₁, q₂⟩

theorem Freezes.emp : Freezes SepProp.emp SepProp.emp := by
  intro h hh
  have e : h = Heap.empty := hh
  subst e
  exact ⟨rfl, Lend.roImage_empty⟩

theorem Freezes.mono {P Q Q' : SepProp} (h : Freezes P Q) (hq : Q ⊢ Q') : Freezes P Q' := by
  intro hh hp
  obtain ⟨hm, hqh⟩ := h hh hp
  exact ⟨hm, hq _ hqh⟩

/-- An already read-only record freezes to itself. -/
theorem Freezes.ro {P : SepProp} (h : ROPlain P) : Freezes P P := by
  intro hh hp
  obtain ⟨hc, hm⟩ := h hh hp
  refine ⟨hm, ?_⟩
  rw [roImage_eq_self hc hm]
  exact hp

/-! ## Base cases: the points-to forms -/

theorem Freezes.pointsTo8 (a : BitVec 64) (b : BitVec 8) : Freezes (a ↦₈ b) (a ↦₈ᵣ b) := by
  intro h hh
  have e : h = Heap.singleton a b := hh
  subst e
  exact ⟨rfl, roImage_singleton a b⟩

theorem Freezes.pointsToBytes (a : BitVec 64) (bs : List (BitVec 8)) : Freezes (a ↦ₛ bs) (a ↦ᵣ bs) := by
  induction bs generalizing a with
  | nil => rw [pointsToBytes_nil, pointsToBytesRO_nil]; exact Freezes.emp
  | cons b bs ih =>
    rw [pointsToBytes_cons, pointsToBytesRO_cons]
    exact (Freezes.pointsTo8 a b).sepConj (ih (a + 1#64))

theorem Freezes.pointsTo64 (a : BitVec 64) (v : BitVec 64) : Freezes (a ↦₆₄ v) (a ↦₆₄ᵣ v) := by
  rw [pointsTo64_eq, pointsTo64RO_eq]; exact Freezes.pointsToBytes _ _

end ConLecheX86.Prove.F11.Nest
