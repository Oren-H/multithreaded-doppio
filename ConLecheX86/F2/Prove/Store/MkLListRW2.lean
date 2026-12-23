import ConLecheX86.F2.Prove.Store.MkLListROC2
import ConLecheX86.Prove.Store.StoreTables
import X86WP.Heap.LendContract
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkLListIn

open ConLecheX86.F2.Prove.Store.MkLList (Args mkLListC)
open ConLecheX86.F2.Prove.Store.MkLListRO (mkLListCR mkLListCR_pre)
open ConLecheX86.Prove.F9 (pointsToWords32RO)

/-- The caller's 32-bit cells (`pointsToWords32`) lend their read-only form `↦₃₂ᵣ*`. -/
theorem lends_hs (a : BitVec 64) (vs : List (BitVec 32)) :
    Lends (ConLecheX86.Prove.Store.pointsToWords32 a vs) (ConLecheX86.Prove.F9.pointsToWords32RO a vs) := by
  induction vs generalizing a with
  | nil => exact Lends.emp
  | cons v vs ih =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons, ConLecheX86.Prove.F9.pointsToWords32RO_cons]
    exact Lends.sepConj (Lends.pointsTo32 a v) (ih _)

/-- The 32-bit cells of the level lists (`pointsToWords32` of the store's views) hold no read-only cell. -/
theorem noRO_words32S (a : BitVec 64) (vs : List (BitVec 32)) :
    SepProp.NoRO (ConLecheX86.Prove.Store.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => exact SepProp.NoRO.emp
  | cons v vs ih =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons]
    exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)

/-- The arena's 32-bit units (the engine's `pointsToWords32`) hold no read-only cell. -/
theorem noRO_units32 (a : BitVec 64) (vs : List (BitVec 32)) :
    SepProp.NoRO (X86WP.Heap.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => rw [X86WP.Heap.pointsToWords32_nil]; exact SepProp.NoRO.emp
  | cons v vs ih =>
    rw [X86WP.Heap.pointsToWords32_cons]
    exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)

/-- The store's cells (second form) hold no read-only cell. -/
theorem noRO_storeCells2 (B S : BitVec 64) (img : StoreImg2) : SepProp.NoRO (StoreCells2 B S img) := by
  simp only [StoreCells2, HotCellsApp2, HotCells]
  repeat (first | exact SepProp.NoRO.pointsTo64 _ _ | exact SepProp.NoRO.pointsToWords64 _ _ |
    exact noRO_words32S _ _ | exact noRO_units32 _ _ | exact SepProp.NoRO.pointsTo32 _ _ |
    apply SepProp.NoRO.sepConj)

variable [XHost]

/-- What the post of a T_GEN make keeps holds no read-only cell (second form). -/
theorem genMadePost2_noRO (m : Option (Handle × Store)) (img : StoreImg2) (g : GenImg) (fw : List Nat) (p : Nat)
    (t s : MachineData) : SepProp.NoRO (GenMadePost2 m img g fw p t s) := by
  unfold GenMadePost2
  exact SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
    SepProp.NoRO.sepConj (SepProp.NoRO.pure _)
      (SepProp.NoRO.sepConj (noRO_storeCells2 _ _ _) (genCells_noro _ _))

/-- **`mkLListC` from `mkLListCR`**: an entry of `st_mk_llist` that meets the contract with the caller's level
cells read-only meets the contract with them owned. -/
theorem mkLListC_of_CR
    (h : ConLecheX86.F2.Prove.Store.MkLListRO.mkLListCR.Meets 0 (Kraken.Labels.label! "st_mk_llist")) :
    ConLecheX86.F2.Prove.Store.MkLList.mkLListC.Meets 0 (Kraken.Labels.label! "st_mk_llist") := by
  have hlend := X86WP.Heap.meets_lend h
    (fun (x : Args) t => ConLecheX86.Prove.Store.pointsToWords32 t.regs.rdi.toBitVec x.hs)
    (fun (x : Args) t => ConLecheX86.Prove.F9.pointsToWords32RO t.regs.rdi.toBitVec x.hs)
    (fun (x : Args) t => StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      GenCells t.regs.r14.toBitVec x.g)
    (fun (x : Args) t s => GenMadePost2 (x.st.internLsC2 (x.hs.map (fun v : BitVec 32 => v.toNat))) x.img x.g []
      (placeU x.img.top (.ls (x.hs.map (fun v : BitVec 32 => v.toNat)))) t s)
    (fun _ _ => lends_hs _ _)
    (fun x t => by
      rw [mkLListCR_pre]
      exact Entails.of_eq (by ac_rfl))
    (fun _ _ _ => Lend.post_keep_left _ _)
    (fun _ _ _ => genMadePost2_noRO _ _ _ _ _ _ _)
  refine Contract.Meets.refine hlend ?_
  intro y t _m _R hargs hacc _hm
  refine ⟨y, emp, ?_, hargs, hacc, ?_, fun _ hr => hr, fun _ _ he => he⟩
  · show StoreCells2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec y.img ∗
        GenCells t.noMem.regs.r14.toBitVec y.g ∗
        ConLecheX86.Prove.Store.pointsToWords32 t.noMem.regs.rdi.toBitVec y.hs ⊢
      (ConLecheX86.Prove.Store.pointsToWords32 t.noMem.regs.rdi.toBitVec y.hs ∗
        (StoreCells2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec y.img ∗
          GenCells t.noMem.regs.r14.toBitVec y.g)) ∗ emp
    rw [sepConj_emp]
    exact Entails.of_eq (by ac_rfl)
  · intro s
    show (ConLecheX86.Prove.Store.pointsToWords32 t.noMem.regs.rdi.toBitVec y.hs ∗
        GenMadePost2 (y.st.internLsC2 (y.hs.map (·.toNat))) y.img y.g []
          (placeU y.img.top (.ls (y.hs.map (·.toNat)))) t.noMem s) ∗ emp ⊢
      GenMadePost2 (y.st.internLsC2 (y.hs.map (·.toNat))) y.img y.g []
          (placeU y.img.top (.ls (y.hs.map (·.toNat)))) t.noMem s ∗
        ConLecheX86.Prove.Store.pointsToWords32 t.noMem.regs.rdi.toBitVec y.hs
    rw [sepConj_emp]
    exact Entails.of_eq (by ac_rfl)

end ConLecheX86.F2.Prove.Store.MkLListIn
