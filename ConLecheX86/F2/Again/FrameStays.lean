import ConLecheX86.F2.Again.FoldHead
import ConLecheX86.F2.Again.Outside
import ConLecheX86.Isa.Loose

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Isa.Loose
open ConLecheX86.Isa
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.Prove.Exit (Saved ExitCells)

namespace ConLecheX86.F2.Again

/-- A byte of the state block beside the tables' count words does not differ. -/
theorem block_stays {p : Places} {y : BitVec 64} {q : Nat × Nat} (hq : q ∈ blockParts) (hy : InRegion (p.S + BitVec.ofNat 64 q.1) q.2 y) : ¬ Outside1 p y.toNat :=
  not_outside1 (q := (p.S + BitVec.ofNat 64 q.1, q.2)) (List.mem_append_left _ (List.mem_map.mpr ⟨q, List.mem_append_left _ hq, rfl⟩)) hy

/-- The named words lie there. -/
theorem blockAt_stays {p : Places} {y : BitVec 64} (h : BlockAt p.S y) : ¬ Outside1 p y.toNat := by
  rcases h with (h | h | h | h | h | h | h) | h | h | h | h | h | h | h
  · exact block_stays (q := (0, 152)) (by decide) (by unfold InRegion at *; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  · exact block_stays (q := (0, 152)) (by decide) (by unfold InRegion at *; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  · exact block_stays (q := (0, 152)) (by decide) (by unfold InRegion at *; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  · exact block_stays (q := (0, 152)) (by decide) (by unfold InRegion at *; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  · exact block_stays (q := (0, 152)) (by decide) (by unfold InRegion at *; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  · exact block_stays (q := (0, 152)) (by decide) (by unfold InRegion at *; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  · exact block_stays (q := (0, 152)) (by decide) (by unfold InRegion at *; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  all_goals exact block_stays (q := (352, 3744)) (by decide) (by unfold InRegion at *; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))

/-- **The first fold's frame is left by what may differ.** -/
theorem frame_stays {x : CallArgs} {w : Saved} {top B v : BitVec 64} {ws : List (BitVec 64)} {hE hB : Heap} {p : Places} (hS : p.S = Wof x) (hW : p.W = x.work) (hL : p.L = x.wlen)
    (hw : (BlockWords x w top B).holds hE) (hout : ∀ y, hB.phys y ≠ none → ¬ InRegion x.work x.wlen y) :
    Loose (Outside1 p) (memRegion (top - 8#64) 8 ∗ (exactly hE ∗ (((Wof x + 57737216#64) ↦₆₄* ws) ∗ (Flag (Wof x) v ∗ exactly hB)))) ⊢
      memRegion (top - 8#64) 8 ∗ (ExitCells (Wof x) w ∗ ((∃∗ v', Flag (Wof x) v') ∗ (anyHeap ∗ exactly hB))) := by
  have e1 : Loose (Outside1 p) (exactly hE) ⊢ ExitCells (Wof x) w ∗ anyHeap := by
    refine entails_trans (loose_out fun h hh a ha => ?_) fun h hh => ?_
    · obtain rfl := hh
      exact blockAt_stays (hS ▸ ((owns_block x w top B) _ hw).1 a |>.mpr ha)
    · obtain rfl := hh
      exact sepConj_mono_right (entails_anyHeap _) _ hw
  have e2 : Loose (Outside1 p) (Flag (Wof x) v) ⊢ ∃∗ v', Flag (Wof x) v' := entails_trans (loose_to_region (pointsTo64_memRegion _ _)) (Entails.of_eq (memRegion_eight _))
  have e3 : Loose (Outside1 p) (exactly hB) ⊢ exactly hB := loose_out fun h hh a ha hd => by
    obtain rfl := hh
    exact hout a ha (by rw [← hW, ← hL]; exact ((outside1_iff p a).mp hd).1)
  refine entails_trans loose_sepConj (sepConj_mono loose_region (entails_trans loose_sepConj (entails_trans (sepConj_mono e1 (entails_trans loose_sepConj (sepConj_mono (entails_anyHeap _)
    (entails_trans loose_sepConj (sepConj_mono e2 e3))))) ?_)))
  refine entails_trans (Entails.of_eq (Q := (anyHeap ∗ anyHeap) ∗ (ExitCells (Wof x) w ∗ ((∃∗ v', Flag (Wof x) v') ∗ exactly hB))) (by ac_rfl)) ?_
  refine entails_trans (sepConj_mono_left (entails_anyHeap _)) (Entails.of_eq (by ac_rfl))

end ConLecheX86.F2.Again
