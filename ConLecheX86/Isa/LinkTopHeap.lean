import X86WP.Heap.Lend
import ConLecheX86.Check.Statement2

open Kraken.X64

namespace ConLecheX86.Engine.TopHeap

open X86WP.Heap X86WP.Heap.SepProp
open ConLecheX86.Check

/-- The read-only cells of `h`. -/
def roPart (h : Heap) : Heap where
  phys a := match h.phys a with
    | some (.ro b) => some (.ro b)
    | _ => none
  mapped _ := false

def rcell : Option HeapCell → BitVec 8 → Option HeapCell
  | some (.rw _), b' => some (.rw b')
  | c, _ => c

def refresh (h : Heap) (g : BitVec 64 → BitVec 8) : Heap where
  phys a := rcell (h.phys a) (g a)
  mapped := h.mapped

theorem cd_rcell_left {c d : Option HeapCell} (b : BitVec 8) (h : Heap.CellDisjoint c d) :
    Heap.CellDisjoint (rcell c b) d := by
  rcases c with _ | ⟨x | x⟩
  · exact h
  · have : d = none := Heap.CellDisjoint.rw_left.mp h
    subst this; exact Heap.CellDisjoint.none_right _
  · exact h

theorem cd_rcell_right {c d : Option HeapCell} (b : BitVec 8) (h : Heap.CellDisjoint c d) :
    Heap.CellDisjoint c (rcell d b) :=
  (cd_rcell_left b h.symm).symm

theorem disjoint_refresh_left {h₁ h₂ : Heap} (g : BitVec 64 → BitVec 8) (hd : h₁.Disjoint h₂) :
    (refresh h₁ g).Disjoint h₂ :=
  ⟨fun a => cd_rcell_left (g a) (hd.1 a), hd.2⟩

theorem disjoint_refresh {h₁ h₂ : Heap} (g : BitVec 64 → BitVec 8) (hd : h₁.Disjoint h₂) :
    (refresh h₁ g).Disjoint (refresh h₂ g) :=
  ⟨fun a => cd_rcell_right (g a) (cd_rcell_left (g a) (hd.1 a)), hd.2⟩

theorem rcell_or (c d : Option HeapCell) (b : BitVec 8) :
    rcell (c.or d) b = (rcell c b).or (rcell d b) := by
  rcases c with _ | ⟨x | x⟩ <;> rfl

theorem refresh_union (h₁ h₂ : Heap) (g : BitVec 64 → BitVec 8) :
    refresh (h₁.union h₂) g = (refresh h₁ g).union (refresh h₂ g) := by
  apply Heap.ext <;> funext a <;> simp only [refresh, Heap.union_phys, Heap.union_mapped, rcell_or]

theorem refresh_of_ro {h : Heap} (hro : ∀ a c, h.phys a = some c → ∃ b, c = .ro b)
    (g : BitVec 64 → BitVec 8) : refresh h g = h := by
  cases h with
  | mk phys mapped =>
    simp only [refresh, Heap.mk.injEq, and_true]
    funext a
    rcases e : phys a with _ | ⟨x | x⟩
    · rfl
    · obtain ⟨b, hb⟩ := hro a _ e; cases hb
    · rfl

theorem holds_refresh_sepConj {P Q P' Q' : SepProp} {g : BitVec 64 → BitVec 8} {h : Heap}
    (hPQ : (P ∗ Q).holds h) (hP : ∀ h, P.holds h → P'.holds (refresh h g))
    (hQ : ∀ h, Q.holds h → Q'.holds (refresh h g)) : (P' ∗ Q').holds (refresh h g) := by
  obtain ⟨h₁, h₂, hd, rfl, h1, h2⟩ := hPQ
  exact ⟨_, _, disjoint_refresh g hd, refresh_union h₁ h₂ g, hP _ h1, hQ _ h2⟩

theorem holds_refresh_ro {P : SepProp} (hP : ROPlain P) {g : BitVec 64 → BitVec 8} {h : Heap}
    (hh : P.holds h) : P.holds (refresh h g) := by
  rw [refresh_of_ro (hP h hh).1 g]; exact hh

theorem refresh_bytesK_rw (a : BitVec 64) (bs : List (BitVec 8)) (g : BitVec 64 → BitVec 8) :
    refresh (Heap.bytesK .rw a bs) g = regionHeap a bs.length g := by
  unfold refresh regionHeap
  congr 1
  funext x
  simp only [Heap.bytesK]
  by_cases hx : InRegion a bs.length x
  · have hx' : (x - a).toNat < bs.length := hx
    rw [dite_eq_left_of_eq_true (eq_true hx'), ite_eq_left_of_eq_true _ _ (eq_true hx)]; rfl
  · have hx' : ¬ (x - a).toNat < bs.length := hx
    rw [dite_eq_right_of_eq_false (eq_false hx'), ite_eq_right_of_eq_false _ _ (eq_false hx)]; rfl

theorem holds_refresh_work {a : BitVec 64} {bs : List (BitVec 8)} {g : BitVec 64 → BitVec 8} {h : Heap}
    (hh : (pointsToBytes a bs).holds h) : (memRegion a bs.length).holds (refresh h g) := by
  obtain ⟨_, rfl⟩ := pointsToBytes_holds.mp hh
  rw [refresh_bytesK_rw]
  exact ⟨g, rfl⟩

theorem roPlain_imageFrom [Kraken.Labels] (addr : Nat → Int64) :
    ∀ (ds : List Directive) (i : Nat), ROPlain (imageFrom addr ds i)
  | [], _ => ROPlain.emp
  | _ :: ds, i => (ROPlain.pointsToBytesRO _ _).sepConj (roPlain_imageFrom addr ds (i + 1))

theorem roPlain_textImage [Host] (code ro : Program) (k0 k1 : Nat) :
    ROPlain (textImage code ro k0 k1) :=
  (roPlain_imageFrom _ code 0).sepConj (roPlain_imageFrom _ ro 0)

/-! ## The shared read-only cells -/

theorem disjoint_roPart {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) :
    h₁.Disjoint ((roPart h₁).union h₂) := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have hc := hd.1 a
    simp only [Heap.union_phys, roPart]
    rcases e : h₁.phys a with _ | ⟨x | x⟩
    · exact Heap.CellDisjoint.none_left _
    · rw [e] at hc; simpa using hc
    · exact Or.inr (Or.inr ⟨x, rfl, rfl⟩)
  · rcases hd.2 a with h | h
    · exact Or.inl h
    · right; simp [roPart, h]

theorem union_roPart_phys (h₁ h₂ : Heap) (a : BitVec 64) :
    (h₁.union ((roPart h₁).union h₂)).phys a = (h₁.union h₂).phys a := by
  simp only [Heap.union_phys, roPart]
  rcases h₁.phys a with _ | ⟨x | x⟩ <;> rfl

theorem kmatches_of_phys {h h' : Heap} {m : Mem 64} (he : ∀ a, h'.phys a = h.phys a)
    (hk : h.KMatches m) : h'.KMatches m :=
  fun a c hc => hk a c ((he a).symm ▸ hc)

theorem kmatches_right {hA hB : Heap} {m : Mem 64} (hd : hA.Disjoint hB)
    (hk : (hA.union hB).KMatches m) : hB.KMatches m := by
  intro a c hc
  apply hk a c
  simp only [Heap.union_phys]
  have hcd := hd.1 a
  rcases e : hA.phys a with _ | c'
  · simpa [e] using hc
  · rw [e, hc] at hcd
    rcases hcd with h | h | ⟨b, h1, h2⟩
    · cases h
    · cases h
    · cases h1; cases h2; rfl

/-- **The memory at the return matches the refreshed heap**: its read-only cells and the frame's from the frame
`roPart h₁ ∪ h₂`, its read-write cells from `g`. -/
theorem kmatches_refresh {h₁ h₂ : Heap} {m : Mem 64} {g : BitVec 64 → BitVec 8}
    (hk : ((roPart h₁).union h₂).KMatches m)
    (hrw : ∀ a b, h₁.phys a = some (.rw b) → m.get? a = some (UInt8.ofBitVec (g a))) :
    ((refresh h₁ g).union h₂).KMatches m := by
  intro a c hc
  simp only [Heap.union_phys, refresh] at hc
  rcases e : h₁.phys a with _ | ⟨x | x⟩
  · rw [e] at hc
    simp only [rcell, Option.none_or] at hc
    apply hk a c
    simp only [Heap.union_phys, roPart, e, Option.none_or]
    exact hc
  · rw [e] at hc
    simp only [rcell, Option.some_or] at hc
    cases hc
    exact hrw a x e
  · rw [e] at hc
    simp only [rcell, Option.some_or] at hc
    cases hc
    apply hk a _
    simp [Heap.union_phys, Heap.union_mapped, roPart, e]

end ConLecheX86.Engine.TopHeap
