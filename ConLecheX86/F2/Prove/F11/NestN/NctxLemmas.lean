import ConLecheX86.F2.Prove.F11.NestN.NctxForms
import ConLecheX86.Prove.F11.StreamRO
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F7.KFacts
import X86WP.Heap.Store
import ConLecheX86.Prove.F9.Words32RO
import X86WP.Heap.Lend
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.NestN.NctxCode
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons)

namespace ConLecheX86.F2.Prove.F11.NestN.Nctx
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.NestN ConLecheX86.Prove.F11.NestN.Nctx

open_if_ns ConLecheX86.F2.Prove.F11

/-! ## Freezing -/

/-- **`P` freezes to `Pro`**: every heap of `P` is plain (byte cells only) and its read-only image holds `Pro`. -/
def Freezes (P Pro : SepProp) : Prop :=
  ∀ h, P.holds h → Lend.Plain h ∧ Pro.holds (Lend.roImage h)

namespace Freezes

theorem sat {P Pro F : SepProp} {m : Mem 64} (hf : Freezes P Pro) (h : m ⊨ P ∗ F) : m ⊨ Pro ∗ F := by
  obtain ⟨hp, hP, h1⟩ := Lend.sat_narrow h
  obtain ⟨hpl, hro⟩ := hf hp hP
  exact Satisfies.mono (sepConj_mono_left (Lend.exactly_le hro)) (Lend.sat_toRO hpl h1)

theorem mono {P Pro Pro' : SepProp} (hf : Freezes P Pro) (hL : Pro ⊢ Pro') : Freezes P Pro' :=
  fun h hP => ⟨(hf h hP).1, hL _ (hf h hP).2⟩

theorem emp : Freezes SepProp.emp SepProp.emp := by
  intro h hh
  rw [show h = Heap.empty from hh, Lend.roImage_empty]
  exact ⟨Lend.plain_empty, rfl⟩

theorem sepConj {P₁ P₂ Q₁ Q₂ : SepProp} (h₁ : Freezes P₁ Q₁) (h₂ : Freezes P₂ Q₂) :
    Freezes (P₁ ∗ P₂) (Q₁ ∗ Q₂) := by
  rintro h ⟨a, b, hd, rfl, ha, hb⟩
  obtain ⟨pa, qa⟩ := h₁ a ha
  obtain ⟨pb, qb⟩ := h₂ b hb
  refine ⟨Lend.plain_union pa pb, ?_⟩
  rw [Lend.roImage_union]
  exact ⟨_, _, Lend.roImage_disjoint hd, rfl, qa, qb⟩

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

end RO

theorem bytesW_W32_surj (bs : List (BitVec 8)) (hl : bs.length = 4) :
    ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

theorem memRegion_four (a : BitVec 64) : memRegion a 4 = (∃∗ v : BitVec 32, a ↦₃₂ v) := by
  rw [memRegion_eq_bytes (by decide)]
  ext h
  constructor
  · rintro ⟨bs, hb⟩
    dsimp only at hb
    rw [pure_sepConj] at hb
    obtain ⟨v, hv⟩ := bytesW_W32_surj bs hb.1
    refine ⟨v, ?_⟩
    show (a ↦₃₂ v).holds h
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e, hv]; exact hb.2
  · rintro ⟨v, hv⟩
    refine ⟨bytesW .W32 v, ?_⟩
    dsimp only at hv ⊢
    rw [pure_sepConj]
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e] at hv
    exact ⟨bytesW_length .W32 v, hv⟩

theorem memRegion_words32 : ∀ (n : Nat) (a : BitVec 64), 4 * n ≤ 2 ^ 64 →
    memRegion a (4 * n) ⊢ ∃∗ old : List (BitVec 32), ⌜old.length = n⌝ ∗ X86WP.Heap.pointsToWords32 a old
  | 0, a, _ => by
    rw [Nat.mul_zero, memRegion_zero]
    refine SepProp.entails_trans ?_ (sepExists_intro [])
    rw [X86WP.Heap.pointsToWords32_nil, sepConj_emp]
    exact Entails.pure_right_only rfl (SepProp.entails_refl _)
  | n + 1, a, h => by
    rw [show 4 * (n + 1) = 4 + 4 * n by lia, memRegion_split a 4 (4 * n) (by lia), memRegion_four]
    refine SepProp.entails_trans (sepConj_mono_right (memRegion_words32 n (a + BitVec.ofNat 64 4) (by lia))) ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun v => ?_
    rw [sepConj_sepExists]
    refine sepExists_elim fun old => ?_
    refine SepProp.entails_trans ?_ (sepExists_intro (v :: old))
    rw [X86WP.Heap.pointsToWords32_cons, sepConj_pure_left_comm]
    refine Entails.pure_left fun hl => Entails.pure_right (by simp [hl]) ?_
    exact SepProp.entails_refl _

/-! ## The tier's geometry and the frame -/

section Geo

variable (T : TierI)

end Geo

/-- **The stack area at a frame of five words** (`[r - 40, r)`: four pushes and the alignment word). -/
theorem frame5 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
        memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 40) h, show (40 : Nat) = 8 + 32 from rfl, memRegion_split _ 8 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (8 + 32) = r - 40#64 := rfl
  have e2 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r.toNat - (8 + 32) - lo.toNat = (r - 40#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e2, e3, e4, e5, e6]
  simp only [sepConj_assoc]

/-! ## Copies out of the read-only chunks -/

theorem ro_take2 {R : RO} {a b : BitVec 64} {A B : List (BitVec 64)} (ha : InRO R a A) (hb : InRO R b B) :
    ROCells R ⊢ ROCells R ∗ (a ↦₆₄ᵣ* A) ∗ (b ↦₆₄ᵣ* B) := by
  refine SepProp.entails_trans (ro_take ha) ?_
  refine SepProp.entails_trans (sepConj_mono_left (ro_take hb)) ?_
  xent

theorem ro_give2 {R : RO} {a b : BitVec 64} {A B : List (BitVec 64)} (ha : InRO R a A) (hb : InRO R b B) :
    ROCells R ∗ (a ↦₆₄ᵣ* A) ∗ (b ↦₆₄ᵣ* B) ⊢ ROCells R := by
  refine SepProp.entails_trans ?_ (ro_give ha)
  refine SepProp.entails_trans ?_ (sepConj_mono_left (ro_give hb))
  xent

theorem ro_eq2 {R : RO} {a b : BitVec 64} {A B : List (BitVec 64)} (ha : InRO R a A) (hb : InRO R b B) :
    ROCells R = ROCells R ∗ (a ↦₆₄ᵣ* A) ∗ (b ↦₆₄ᵣ* B) :=
  SepProp.Entails.antisymm (ro_take2 ha hb) (ro_give2 ha hb)

theorem ro_eq1 {R : RO} {a : BitVec 64} {A : List (BitVec 64)} (ha : InRO R a A) :
    ROCells R = ROCells R ∗ (a ↦₆₄ᵣ* A) :=
  SepProp.Entails.antisymm (ro_take ha) (ro_give ha)

theorem InRO.rd [XHost] {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (hR : ROAcc R) (h : InRO R a rec) :
    RdOK a (8 * rec.length) := by
  induction R with
  | nil => obtain ⟨c, hc, -⟩ := h; cases hc
  | cons c R ih =>
    obtain ⟨c', hc', o, rfl, hl, hr⟩ := h
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact hR.1.sub _ _ (by lia)
    · exact ih hR.2 ⟨c', hc', o, rfl, hl, hr⟩

end ConLecheX86.F2.Prove.F11.NestN.Nctx
