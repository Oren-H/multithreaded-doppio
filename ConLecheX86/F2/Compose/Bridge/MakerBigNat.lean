import X86WP.Heap.LendContract
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Compose.Bridge.MakerKFacts
import ConLecheX86.F2.Compose.Bridge.MakerKnotIntern
import ConLecheX86.F2.Compose.Bridge.MakerKnotC2
import ConLecheX86.F2.Prove.F7.LitMajor
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.View.RBitsIntern
import ConLecheX86.F2.Prove.PinsC16.InternC2Facts
import ConLecheX86.F2.Model2.RepairC2Back
import ConLecheX86.Compose.Bridge.MakerKnot
import ConLecheX86.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (LiveE KnotWords)
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View

namespace ConLecheX86.F2.Compose.Bridge.MakerKnot

variable [XHost]

/-! ## The lend step -/

omit [XHost] in
/-- The arena's 32-bit units (the engine's `pointsToWords32`) hold no read-only cell (as `F5.MkAppNK.units32_noRO`). -/
theorem bigNat_units32_noRO (a : BitVec 64) (vs : List (BitVec 32)) :
    SepProp.NoRO (X86WP.Heap.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => rw [X86WP.Heap.pointsToWords32_nil]; exact SepProp.NoRO.emp
  | cons v vs ih =>
    rw [X86WP.Heap.pointsToWords32_cons]
    exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)

/-- T_GEN's and the store's cells (second form) hold no read-only cell. -/
theorem genMadePost2_noRO (m : Option (Handle × Store)) (img : StoreImg2) (g : GenImg) (fw : List Nat) (p : Nat)
    (t s : MachineData) : SepProp.NoRO (GenMadePost2 m img g fw p t s) := by
  unfold GenMadePost2
  refine SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
    SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (SepProp.NoRO.sepConj ?_ (genCells_noro _ _))
  simp only [StoreCells2, HotCellsApp2, HotCells]
  repeat (first
    | exact SepProp.NoRO.pointsTo64 _ _
    | exact SepProp.NoRO.pointsTo32 _ _
    | exact SepProp.NoRO.pointsToWords64 _ _
    | exact words32_noro _ _
    | exact bigNat_units32_noRO _ _
    | exact SepProp.NoRO.memRegion _ _
    | exact SepProp.NoRO.emp
    | exact SepProp.NoRO.pure _
    | apply SepProp.NoRO.sepConj)

theorem mkBigNat_lend {entry : Int64} (h : ConLecheX86.F2.Prove.Store.MkBigNat.mkBigNatC.Meets 0 entry) :
    (lendC ConLecheX86.F2.Prove.Store.MkBigNat.mkBigNatC (fun x t => t.regs.rdi.toBitVec ↦₆₄* x.ls)
      (fun x t => (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g) ∗
        LitCell t.regs.r14.toBitVec x.lr)
      (fun x t s => GenMadePost2 (x.st.mkNatLitC2 (limbVal x.ls)) x.img x.g [2]
          (placeU x.img.top (.e (.natLit (limbVal x.ls)))) t s ∗
        LitCell t.regs.r14.toBitVec x.lr)).Meets 0 entry :=
  meets_lend h _ (fun x t => t.regs.rdi.toBitVec ↦₆₄ᵣ* x.ls) _ _
    (fun _ _ => Lends.pointsToWords64 _ _)
    (fun _ _ => by rw [sepConj_comm]; exact entails_refl _)
    (fun _ _ _ => sepConj_mono_right (entails_anyHeap _))
    (fun _ _ _ => SepProp.NoRO.sepConj (genMadePost2_noRO _ _ _ _ _ _ _) (SepProp.NoRO.pointsTo64 _ _))

/-! ## The bridge -/

end ConLecheX86.F2.Compose.Bridge.MakerKnot
