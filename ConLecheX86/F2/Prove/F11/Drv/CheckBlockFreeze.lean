import ConLecheX86.F2.Prove.F11.KCallees
import X86WP.Heap.Lend
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp

namespace ConLecheX86.F2.Prove.F11.Drv.CheckBlock
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.CheckBlock

open ConLecheX86.Prove.F11 (RO ROCells)

/-! ## Freezing: an exclusive assertion and its read-only image -/

/-- **`P` freezes to `Pro`**: every heap of `P` is plain (byte cells only) and its read-only image holds `Pro`. -/
def cbFreezes (P Pro : SepProp) : Prop :=
  ∀ h, P.holds h → Lend.Plain h ∧ Pro.holds (Lend.roImage h)

namespace cbFreezes

/-- **Freezing at the `Satisfies` level**: the exclusive part `P` of a memory's assertion becomes `Pro`. -/
theorem sat {P Pro F : SepProp} {m : Mem 64} (hf : cbFreezes P Pro) (h : m ⊨ P ∗ F) : m ⊨ Pro ∗ F := by
  obtain ⟨hp, hP, h1⟩ := Lend.sat_narrow h
  obtain ⟨hpl, hro⟩ := hf hp hP
  exact SepProp.Satisfies.mono (sepConj_mono_left (Lend.exactly_le hro)) (Lend.sat_toRO hpl h1)

/-- **Freezing a part in the middle**: `m ⊨ A ∗ (P ∗ F) → m ⊨ A ∗ (Pro ∗ F)`. -/
theorem sat_mid {A P Pro F : SepProp} {m : Mem 64} (hf : cbFreezes P Pro) (h : m ⊨ A ∗ (P ∗ F)) :
    m ⊨ A ∗ (Pro ∗ F) := by
  rw [sepConj_left_comm] at h ⊢
  exact hf.sat h

theorem emp : cbFreezes SepProp.emp SepProp.emp := by
  intro h hh
  rw [show h = Heap.empty from hh, Lend.roImage_empty]
  exact ⟨Lend.plain_empty, rfl⟩

theorem sepConj {P₁ P₂ Q₁ Q₂ : SepProp} (h₁ : cbFreezes P₁ Q₁) (h₂ : cbFreezes P₂ Q₂) :
    cbFreezes (P₁ ∗ P₂) (Q₁ ∗ Q₂) := by
  rintro h ⟨a, b, hd, rfl, ha, hb⟩
  obtain ⟨pa, qa⟩ := h₁ a ha
  obtain ⟨pb, qb⟩ := h₂ b hb
  refine ⟨Lend.plain_union pa pb, ?_⟩
  rw [Lend.roImage_union]
  exact ⟨_, _, Lend.roImage_disjoint hd, rfl, qa, qb⟩

theorem bytes (a : BitVec 64) (bs : List (BitVec 8)) : cbFreezes (a ↦ₛ bs) (a ↦ᵣ bs) := by
  intro h hh
  obtain ⟨hl, rfl⟩ := pointsToBytes_holds.mp hh
  refine ⟨Lend.Plain.of_mapped rfl, ?_⟩
  rw [Lend.roImage_bytesK_rw]
  exact (pointsToBytesRO_holds hl).mpr rfl

theorem pointsTo64 (a v : BitVec 64) : cbFreezes (a ↦₆₄ v) (a ↦₆₄ᵣ v) := by
  rw [pointsTo64_eq, pointsTo64RO_eq]; exact bytes _ _

theorem words64 (a : BitVec 64) (ws : List (BitVec 64)) : cbFreezes (a ↦₆₄* ws) (a ↦₆₄ᵣ* ws) := by
  induction ws generalizing a with
  | nil => rw [pointsToWords64_nil, pointsToWords64RO_nil]; exact emp
  | cons w ws ih =>
    rw [pointsToWords64_cons, pointsToWords64RO_cons]
    exact sepConj (pointsTo64 a w) (ih (a + 8#64))

end cbFreezes

/-! ## The freeze of `ib_check_block`'s SHAPE records -/

/-- **One word list freezes**: exclusive words at `a` become the read-only words at `a`. Use it with
`cbFreezes.sat` (`m ⊨ P ∗ F → m ⊨ Pro ∗ F`) or `cbFreezes.sat_mid` (a part in the middle). -/
theorem frz_words (a : BitVec 64) (ws : List (BitVec 64)) : cbFreezes (a ↦₆₄* ws) (a ↦₆₄ᵣ* ws) :=
  cbFreezes.words64 a ws

/-- **THE FREEZE OF `ib_check_block`'s SHAPE RECORDS**: the header words at `rt` and the member words at
`rt + 72`, written and held exclusively, become the first two read-only chunks of the list its callees take. One
way: the caller does not get the exclusive cells back, and no call of the region lends anything. -/
theorem frz_shape_cells {rt : BitVec 64} {hdr' mw' : List (BitVec 64)} {R : RO} {F : SepProp} {m : Mem 64}
    (h : m ⊨ (rt ↦₆₄* hdr') ∗ ((rt + 72#64) ↦₆₄* mw') ∗ ROCells R ∗ F) :
    m ⊨ ROCells ((rt, hdr') :: (rt + 72#64, mw') :: R) ∗ F := by
  have h1 := (frz_words rt hdr').sat h
  have h2 := (frz_words (rt + 72#64) mw').sat_mid h1
  refine SepProp.Satisfies.mono ?_ h2
  show _ ⊢ ROCells ((rt, hdr') :: (rt + 72#64, mw') :: R) ∗ F
  simp only [ROCells]
  xent

end ConLecheX86.F2.Prove.F11.Drv.CheckBlock
