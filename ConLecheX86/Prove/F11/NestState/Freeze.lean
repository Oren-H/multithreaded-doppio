import ConLecheX86.Prove.F11.NestState
import X86WP.Heap.Store
import ConLecheX86.Prove.F9.Words32RO
import X86WP.Heap.Lend

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons)

namespace ConLecheX86.Prove.F11.NestSt

open ConLecheX86.Prove.F11
open ConLecheX86.Model ConLecheX86.Model.Ind

/-! ## `Freezes` -/

/-- **`P` freezes to `Pro`**: every heap of `P` is plain (byte cells only) and its read-only image holds `Pro`. -/
def Freezes (P Pro : SepProp) : Prop :=
  ∀ h, P.holds h → Lend.Plain h ∧ Pro.holds (Lend.roImage h)

namespace Freezes

/-- **Freezing at the `Satisfies` level**: the exclusive part `P` of a memory's assertion becomes `Pro`. -/
theorem sat {P Pro F : SepProp} {m : Mem 64} (hf : Freezes P Pro) (h : m ⊨ P ∗ F) : m ⊨ Pro ∗ F := by
  obtain ⟨hp, hP, h1⟩ := Lend.sat_narrow h
  obtain ⟨hpl, hro⟩ := hf hp hP
  exact Satisfies.mono (sepConj_mono_left (Lend.exactly_le hro)) (Lend.sat_toRO hpl h1)

/-- **Freezing a part in the middle**: `m ⊨ A ∗ (P ∗ F) → m ⊨ A ∗ (Pro ∗ F)`. -/
theorem sat_mid {A P Pro F : SepProp} {m : Mem 64} (hf : Freezes P Pro) (h : m ⊨ A ∗ (P ∗ F)) :
    m ⊨ A ∗ (Pro ∗ F) := by
  rw [sepConj_left_comm] at h ⊢
  exact hf.sat h

theorem mono {P Pro Pro' : SepProp} (hf : Freezes P Pro) (hL : Pro ⊢ Pro') : Freezes P Pro' :=
  fun h hP => ⟨(hf h hP).1, hL _ (hf h hP).2⟩

theorem of_entails {P P' Pro : SepProp} (hP : P' ⊢ P) (hf : Freezes P Pro) : Freezes P' Pro :=
  fun h hh => hf h (hP h hh)

theorem emp : Freezes SepProp.emp SepProp.emp := by
  intro h hh
  rw [show h = Heap.empty from hh, Lend.roImage_empty]
  exact ⟨Lend.plain_empty, rfl⟩

theorem pure (φ : Prop) : Freezes ⌜φ⌝ ⌜φ⌝ := by
  rintro h ⟨rfl, hφ⟩
  rw [Lend.roImage_empty]
  exact ⟨Lend.plain_empty, rfl, hφ⟩

theorem sepExists {α : Sort _} {P Pro : α → SepProp} (h : ∀ x, Freezes (P x) (Pro x)) :
    Freezes (SepProp.sepExists P) (SepProp.sepExists Pro) := by
  rintro hh ⟨x, hx⟩
  exact ⟨(h x hh hx).1, x, (h x hh hx).2⟩

theorem sepConj {P₁ P₂ Q₁ Q₂ : SepProp} (h₁ : Freezes P₁ Q₁) (h₂ : Freezes P₂ Q₂) :
    Freezes (P₁ ∗ P₂) (Q₁ ∗ Q₂) := by
  rintro h ⟨a, b, hd, rfl, ha, hb⟩
  obtain ⟨pa, qa⟩ := h₁ a ha
  obtain ⟨pb, qb⟩ := h₂ b hb
  refine ⟨Lend.plain_union pa pb, ?_⟩
  rw [Lend.roImage_union]
  exact ⟨_, _, Lend.roImage_disjoint hd, rfl, qa, qb⟩

/-- A read-only view freezes to itself (its image is itself). -/
theorem of_roPlain {P : SepProp} (hP : ROPlain P) : Freezes P P := by
  intro h hh
  obtain ⟨hc, hm⟩ := hP h hh
  have e : Lend.roImage h = h := by
    apply Heap.ext
    · funext a
      rw [Lend.roImage_phys]
      cases ea : h.phys a with
      | none => rfl
      | some c => obtain ⟨b, rfl⟩ := hc a c ea; rfl
    · funext a; rw [Lend.roImage_mapped, hm]
  exact ⟨Lend.Plain.of_mapped hm, by rw [e]; exact hh⟩

/-! ### The cells -/

theorem bytes (a : BitVec 64) (bs : List (BitVec 8)) : Freezes (a ↦ₛ bs) (a ↦ᵣ bs) := by
  intro h hh
  obtain ⟨hl, rfl⟩ := pointsToBytes_holds.mp hh
  refine ⟨Lend.Plain.of_mapped rfl, ?_⟩
  rw [Lend.roImage_bytesK_rw]
  exact (pointsToBytesRO_holds hl).mpr rfl

theorem pointsTo32 (a : BitVec 64) (v : BitVec 32) : Freezes (a ↦₃₂ v) (a ↦₃₂ᵣ v) := by
  rw [pointsTo32_eq, pointsTo32RO_eq]; exact bytes _ _

theorem pointsTo64 (a v : BitVec 64) : Freezes (a ↦₆₄ v) (a ↦₆₄ᵣ v) := by
  rw [pointsTo64_eq, pointsTo64RO_eq]; exact bytes _ _

theorem words64 (a : BitVec 64) (ws : List (BitVec 64)) : Freezes (a ↦₆₄* ws) (a ↦₆₄ᵣ* ws) := by
  induction ws generalizing a with
  | nil => rw [pointsToWords64_nil, pointsToWords64RO_nil]; exact emp
  | cons w ws ih =>
    rw [pointsToWords64_cons, pointsToWords64RO_cons]
    exact sepConj (pointsTo64 a w) (ih (a + 8#64))

theorem words32 (a : BitVec 64) (vs : List (BitVec 32)) :
    Freezes (X86WP.Heap.pointsToWords32 a vs) (pointsToWords32RO a vs) := by
  induction vs generalizing a with
  | nil => exact emp
  | cons v vs ih => exact sepConj (pointsTo32 a v) (ih (a + 4#64))

end Freezes

/-! ### The same at the `Satisfies` level, one lemma per cell form (left part and middle part) -/

theorem sat_freezeWords64 {a : BitVec 64} {ws : List (BitVec 64)} {F : SepProp} {m : Mem 64}
    (h : m ⊨ (a ↦₆₄* ws) ∗ F) : m ⊨ (a ↦₆₄ᵣ* ws) ∗ F := (Freezes.words64 a ws).sat h

/-! ## Read-only views: `ROPlain` and duplication -/

namespace RO

theorem words32RO (a : BitVec 64) (vs : List (BitVec 32)) : ROPlain (pointsToWords32RO a vs) := by
  induction vs generalizing a with
  | nil => exact ROPlain.emp
  | cons v vs ih => exact (ROPlain.pointsTo32RO a v).sepConj (ih _)

variable [XHost]

theorem hsRO (L : BitVec 64) (hs : List Handle) : ROPlain (HsRO L hs) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (words32RO _ _)

theorem lpsRO (A : BitVec 64) (l : List Handle) : ROPlain (LpsRO A l) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (words32RO _ _)

theorem nfsChain (h : BitVec 64) (nfs : List NestCtorNf) : ROPlain (Nest.NfsChain h nfs) := by
  induction nfs generalizing h with
  | nil => exact ROPlain.pure _
  | cons nf nfs ih =>
    exact ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj
      ((ROPlain.pointsToWords64RO _ _).sepConj ((hsRO _ _).sepConj (ih _)))

theorem nfsRO (a : BitVec 64) (e : NestCtorNf) : ROPlain (F11.NfsRO a e) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj (hsRO _ _))

theorem nfsCellsRO (as : List (BitVec 64)) (es : List NestCtorNf) : ROPlain (F11.nfsCellsRO as es) := by
  induction as generalizing es with
  | nil => exact ROPlain.emp
  | cons a as ih =>
    cases es with
    | nil => exact ROPlain.emp
    | cons e es => exact (nfsRO a e).sepConj (ih es)

/-! ### Duplication -/

theorem nfsChain_dup (h : BitVec 64) (nfs : List NestCtorNf) :
    Nest.NfsChain h nfs ⊢ Nest.NfsChain h nfs ∗ Nest.NfsChain h nfs :=
  Lend.dup (nfsChain h nfs)

end RO

end ConLecheX86.Prove.F11.NestSt
