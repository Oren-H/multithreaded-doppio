import ConLecheX86.Prove.F9.PinsC.ReducePinIface
import ConLecheX86.Prove.F9.Words32RO
import X86WP.Heap.LendContract
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons)
open ConLecheX86.Prove.F9.PinsC

namespace ConLecheX86.Prove.F9.PinsC.ReducePin

/-- The heap layer's owned u32 cells lend as the read-only cells. -/
theorem pml_lends_w32 (a : BitVec 64) (vs : List (BitVec 32)) :
    Lends (X86WP.Heap.pointsToWords32 a vs) (pointsToWords32RO a vs) := by
  induction vs generalizing a with
  | nil => rw [X86WP.Heap.pointsToWords32_nil, pointsToWords32RO_nil]; exact Lends.emp
  | cons v vs ih =>
    rw [X86WP.Heap.pointsToWords32_cons, pointsToWords32RO_cons]
    exact Lends.sepConj (Lends.pointsTo32 a v) (ih _)

/-- The caller's cells (and anything else) lend as the cells `pin_matches` reads. -/
theorem lends_pmCellsW (pm : PMArgs) : Lends (PMCellsW pm ∗ anyHeap) (PMCells pm) := by
  have h : Lends (PMCellsW pm ∗ anyHeap) (PMCells pm ∗ emp) := by
    refine Lends.sepConj ?_ (Lends.keep anyHeap)
    unfold PMCellsW PMCells
    exact Lends.sepConj (Lends.pointsTo32 _ _) (Lends.sepConj (pml_lends_w32 _ _)
      (Lends.sepConj (Lends.pointsTo32 _ _) (Lends.sepConj (Lends.pointsTo32 _ _)
        (Lends.sepConj (Lends.pointsTo32 _ _) (pml_lends_w32 _ _)))))
  rw [sepConj_emp] at h
  exact h

structure PMOE where
  pm : PMArgs
  O : SepProp
  hE : O ⊢ PMCellsW pm ∗ anyHeap

/-- `pinMatchesC` over the ghost `PMOE` (only `pm` is read). -/
def pinMatchesE [XHost] : Contract PMOE where
  pre x t := pinMatchesC.pre x.pm t
  args x t := pinMatchesC.args x.pm t
  post x t s := pinMatchesC.post x.pm t s
  res x t s := pinMatchesC.res x.pm t s
  acc x t := pinMatchesC.acc x.pm t
  ends x t a s := pinMatchesC.ends x.pm t a s

theorem pinMatchesE_of [XHost] {e : Int64} (h : pinMatchesC.Meets 0 e) : pinMatchesE.Meets 0 e := by
  refine Contract.Meets.refine h ?_
  intro y t _m _R hargs hacc _hm
  refine ⟨y.pm, emp, ?_, hargs, hacc, ?_, fun _ hr => hr, fun _ _ he => he⟩
  · show pinMatchesC.pre y.pm t.noMem ⊢ pinMatchesC.pre y.pm t.noMem ∗ emp
    rw [sepConj_emp]; exact entails_refl _
  · intro s
    show pinMatchesC.post y.pm t.noMem s ∗ emp ⊢ pinMatchesC.post y.pm t.noMem s
    rw [sepConj_emp]; exact entails_refl _

/-- **`pin_matches` with its cells lent from the caller's `O`**: `pinMatchesOC` from `pinMatchesC`. -/
theorem pinMatchesOC_of [XHost] {e : Int64} (h : ConLecheX86.Prove.F9.PinsC.pinMatchesC.Meets 0 e) :
    ConLecheX86.Prove.F9.PinsC.ReducePin.pinMatchesOC.Meets 0 e := by
  have hl : (lendC pinMatchesE (fun x _ => x.O) (fun _ _ => emp) (fun _ _ _ => emp)).Meets 0 e :=
    meets_lend (pinMatchesE_of h) (fun x _ => x.O) (fun x _ => PMCells x.pm) (fun _ _ => emp)
      (fun _ _ _ => emp)
      (fun x _ => Lends.of_entails x.hE (lends_pmCellsW x.pm))
      (fun x t => by
        show PMCells x.pm ∗ emp ⊢ pinMatchesC.pre x.pm t
        rw [sepConj_emp]; exact entails_refl _)
      (fun x t s => by
        show pinMatchesC.post x.pm t s ⊢ emp ∗ anyHeap
        rw [emp_sepConj]; exact entails_anyHeap _)
      (fun _ _ _ => SepProp.NoRO.emp)
  refine Contract.Meets.refine hl ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨ha, hE⟩ := hargs
  refine ⟨⟨y.pm, y.O, hE⟩, emp, ?_, ha, hacc, ?_, fun _ hr => hr, fun _ _ he => he⟩
  · show y.O ⊢ (y.O ∗ emp) ∗ emp
    rw [sepConj_emp, sepConj_emp]; exact entails_refl _
  · intro s
    show (y.O ∗ emp) ∗ emp ⊢ y.O
    rw [sepConj_emp, sepConj_emp]; exact entails_refl _

end ConLecheX86.Prove.F9.PinsC.ReducePin
