import ConLecheX86.Prove.F11.HoleMFrame
import ConLecheX86.Prove.Store.AccGrow

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.Prove.F11.Rfv.HoleM

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Replace ConLecheX86.Prove.F11.Rfv
open ConLecheX86.Prove.F5.MkAppN (Args cellAt mkAppNC)

/-! ## No read-only cell in the store's cells -/

theorem noro_w32s (a : BitVec 64) : ∀ l : List (BitVec 32),
    SepProp.NoRO (ConLecheX86.Prove.Store.pointsToWords32 a l)
  | [] => SepProp.NoRO.emp
  | v :: l => SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 a v) (noro_w32s (a + 4#64) l)

theorem noro_hot (S o0 o1 o2 o3 o4 : BitVec 64) (t : HotImg) : SepProp.NoRO (HotCells S o0 o1 o2 o3 o4 t) := by
  unfold HotCells
  exact .sepConj (.pointsTo64 _ _) (.sepConj (.pointsTo64 _ _) (.sepConj (.pointsTo64 _ _)
    (.sepConj (.pointsTo64 _ _) (.sepConj (.pointsTo64 _ _) (noro_w32s _ _)))))

/-! ## The owned buffer lent read-only -/

theorem lends_w32 : ∀ (a : BitVec 64) (l : List (BitVec 32)),
    Lends (X86WP.Heap.pointsToWords32 a l) (a ↦₃₂ᵣ* l)
  | _, [] => Lends.emp
  | a, v :: l => Lends.sepConj (Lends.pointsTo32 a v) (lends_w32 (a + 4#64) l)

variable [XHost]

/-! ## Opening the lent post -/

theorem wpS_openE3L {α : Sort _} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B O F : SepProp} {P : α → SepProp}
    (h : ∀ a, wpS p Q E s (Satisfies (A ∗ B ∗ ((O ∗ P a) ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((O ∗ ∃∗ a, P a) ∗ F))) := by
  rw [sepConj_sepExists O P]; exact wpS_openE3 h

theorem wpS_pure3L {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B O C F : SepProp} (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ ((O ∗ C) ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((O ∗ (⌜φ⌝ ∗ C)) ∗ F))) := by
  rw [sepConj_pure_left_comm O φ C]; exact wpS_pure3 h

/-! ## The buffer given back to the grant -/

omit [XHost] in
theorem sat_rel {m : Mem 64} {P F Q J : SepProp} (r : BitVec 64) (cs : List (BitVec 32)) (sz D1 D2 : Nat)
    (hcs : 4 * cs.length ≤ sz) (hb : D2 + D1 + 8 + sz ≤ 2 ^ 64)
    (h1 : P ⊢ ((X86WP.Heap.pointsToWords32 r cs ∗
        memRegion (r + BitVec.ofNat 64 (4 * cs.length)) (sz - 4 * cs.length)) ∗
      memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 D1) D1 ∗
      memRegion (r - 8#64 - BitVec.ofNat 64 D1 - BitVec.ofNat 64 D2) D2) ∗ F)
    (h2 : memRegion (r - 8#64 - BitVec.ofNat 64 D1 - BitVec.ofNat 64 D2) (D2 + D1 + 8 + sz) ∗ F ⊢ Q ∗ J)
    (hm : m ⊨ P) : m ⊨ Q := by
  refine sat_drop J (entails_trans h1 (entails_trans (sepConj_mono_left ?_) h2)) hm
  have e1 : memRegion r sz = memRegion r (4 * cs.length) ∗
      memRegion (r + BitVec.ofNat 64 (4 * cs.length)) (sz - 4 * cs.length) := by
    have := memRegion_split r (4 * cs.length) (sz - 4 * cs.length) (by omega)
    rwa [show 4 * cs.length + (sz - 4 * cs.length) = sz by omega] at this
  have e2 : memRegion (r - 8#64) (8 + sz) = memRegion (r - 8#64) 8 ∗ memRegion r sz := by
    rw [memRegion_split (r - 8#64) 8 sz (by omega), show r - 8#64 + BitVec.ofNat 64 8 = r from
      BitVec.sub_add_cancel _ _]
  have e3 : memRegion (r - 8#64 - BitVec.ofNat 64 D1) (D1 + (8 + sz)) =
      memRegion (r - 8#64 - BitVec.ofNat 64 D1) D1 ∗ memRegion (r - 8#64) (8 + sz) := by
    rw [memRegion_split _ D1 (8 + sz) (by omega), BitVec.sub_add_cancel]
  have e4 : memRegion (r - 8#64 - BitVec.ofNat 64 D1 - BitVec.ofNat 64 D2) (D2 + D1 + 8 + sz) =
      memRegion (r - 8#64 - BitVec.ofNat 64 D1 - BitVec.ofNat 64 D2) D2 ∗
        memRegion (r - 8#64 - BitVec.ofNat 64 D1) (D1 + (8 + sz)) := by
    rw [show D2 + D1 + 8 + sz = D2 + (D1 + (8 + sz)) by omega, memRegion_split _ D2 (D1 + (8 + sz)) (by omega),
      BitVec.sub_add_cancel]
  rw [e4, e3, e2, e1]
  refine entails_trans (sepConj_mono_left (sepConj_mono_left (words32_region r cs (by omega)))) ?_
  xent

end ConLecheX86.Prove.F11.Rfv.HoleM
