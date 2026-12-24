import ConLecheX86.F2.Prove.F5.InstLiftC
import ConLecheX86.F2.Prove.F5.InstLiftBC
import ConLecheX86.F2.Prove.Walk.TwoWays
import ConLecheX86.F2.Prove.Walk.WkMark

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open ConLecheX86.F2.Prove.Walk (testP two_ways)

namespace ConLecheX86.F2.Prove.F5.InstLiftTwo

variable [XHost] {V : Tables2} {m dd d : Nat}

theorem instLiftC_of_b {entry : Int64} (h : (InstLiftB.instLiftC V m dd).Meets d entry) : (InstLift.instLiftC V m dd).Meets d entry := by
  refine Contract.Meets.refine h ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hc, -⟩ := hargs
  obtain ⟨a1, a2, ⟨a3, -⟩, a4, a5⟩ := hacc
  refine ⟨⟨y.st, y.img, y.vi, y.ws, y.wbase, y.gen, y.lim, y.cs, y.o1, y.o2⟩, Walk.Wn.NumCells t.noMem.regs.r14.toBitVec y.c ∗ memRegion (t.noMem.regs.r14.toBitVec + 3920#64) 8, ?_, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, Nat.le_trans (by decide) h12, h13⟩, ⟨a1, a2, a3, a4, a5⟩, ?_,
    fun _ h => h, fun _ _ h => h⟩
  · refine Entails.of_eq ?_
    simp only [InstLift.instLiftC, InstLiftB.instLiftC, sepConj_assoc]
    ac_rfl
  · intro s
    simp only [InstLift.instLiftC, InstLiftB.instLiftC, sepExists_sepConj]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => sepExists_elim fun gen' => sepExists_elim fun ws' => sepExists_elim fun n1 => sepExists_elim fun n2 => ?_
    simp only [sepConj_assoc]
    refine pure_elim fun ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ => ?_
    refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi' (Entails.sepExists_right gen' (Entails.sepExists_right ws' (Entails.sepExists_right n1
      (Entails.sepExists_right n2 (Entails.sepExists_right y.c ?_)))))))
    refine entails_trans ?_ (pure_intro ⟨g1, g2, g3, g4, g5, g6, g7, hc, g8⟩)
    exact Entails.of_eq (by ac_rfl)

theorem inst_lift_two {k : Nat} (hk : XInfixAt (testP "inst_lift" "inst_lift_b" "inst_lift__door") k) (hA : (InstLift.instLiftC V m dd).Meets d (Kraken.Labels.label! "inst_lift__door"))
    (hB : (InstLiftB.instLiftC V m dd).Meets d (Kraken.Labels.label! "inst_lift_b")) : (InstLift.instLiftC V m dd).Meets d (Kraken.Labels.label! "inst_lift") := by
  refine two_ways hk ⟨fun _ _ _ => rfl, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ _ => rfl, fun _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩ (fun x t _ => ?_) (fun x t _ hc => ?_) hA (instLiftC_of_b hB)
  · obtain ⟨Z, e⟩ := Walk.Wn.numCells_mark2 t.regs.r14.toBitVec x.c
    have r : ∀ {A P C F : SepProp}, P = (C ∗ F) → (A ∗ P) = (C ∗ (A ∗ F)) := fun h => by rw [h, sepConj_left_comm]
    have l : ∀ {A P C F : SepProp}, P = (C ∗ F) → (P ∗ A) = (C ∗ (F ∗ A)) := fun h => by rw [h, sepConj_assoc]
    exact ⟨_, _, Entails.of_eq (r (r (r (l (e.trans (sepConj_left_comm _ _ _))))))⟩
  · exact RdOK.of_wr (hc.1.1.sub 96 8 (by decide))

end ConLecheX86.F2.Prove.F5.InstLiftTwo
