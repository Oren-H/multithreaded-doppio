import ConLecheX86.F2.Prove.F1.Gap.TermBase
import ConLecheX86.F2.Prove.F1.Gap.Bufs

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1.Apply (IdImg IdCells IdAcc)
open ConLecheX86.Prove.Twin (IdKeep)
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F1.Gap

variable [XHost] {V : Tables2} {R : Type}

variable {mk : Nat → R → LineRec} {entry : PState → Nat → R → Except Exit PState} {regs : R → MachineData → Prop} {B Bout : R → MachineData → SepProp} {bacc : R → MachineData → Prop}

/-- The plain contract's post beside the buffer is this contract's. -/
theorem bufG_post (x : GArgs V R) (t s : MachineData) (F : SepProp) :
    (applyG V mk entry regs).post x t s ∗ (Bout x.r t ∗ F) ⊢ (applyBG V mk entry regs B Bout bacc).post x t s ∗ F := by
  simp only [applyG, applyBG, RenE, sepExists_sepConj, sepConj_assoc]
  refine sepExists_elim fun p' => sepExists_elim fun m' => sepExists_elim fun img' => sepExists_elim fun vi' => sepExists_elim fun ids' => sepExists_elim fun g' => ?_
  exact Entails.sepExists_right p' (Entails.sepExists_right m' (Entails.sepExists_right img' (Entails.sepExists_right vi' (Entails.sepExists_right ids' (Entails.sepExists_right g'
    (entails_refl _))))))

/-- **An outcome of the plain contract over the buffer as frame is an outcome of this one.** -/
theorem bufG_of {d : Nat} {x : GArgs V R} {F : SepProp} {ra : Int64} {t : MachineData} {st : MachineState}
    (h : (applyG V mk entry regs).Outcome d x (Bout x.r t.noMem ∗ F) ra t st) : (applyBG V mk entry regs B Bout bacc).Outcome d x F ra t st := by
  rcases h with ⟨hpc, ⟨hrsp, hdf, hsv, hm⟩, hk, hr⟩ | ⟨he, hm⟩
  · refine Or.inl ⟨hpc, ⟨hrsp, hdf, hsv, ?_⟩, hk, hr⟩
    exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Satisfies.mono (bufG_post x t.noMem st.data.noMem F) h) h) hm
  · exact Or.inr ⟨he, ConLecheX86.Prove.F1.Apply.any_absorb hm⟩

omit [XHost] in
/-- What stands before the frame is any memory. -/
theorem any_end {A F : SepProp} : A ∗ F ⊢ anyHeap ∗ F := sepConj_mono_left (entails_anyHeap _)

omit [XHost] in
/-- One piece more before the frame. -/
theorem any_more {A B F : SepProp} (h : B ⊢ anyHeap ∗ F) : A ∗ B ⊢ anyHeap ∗ F := by
  refine entails_trans (sepConj_mono_right h) ?_
  rw [← sepConj_assoc]
  exact sepConj_mono_left (entails_anyHeap _)

/-- A give-up, the caller's cells kept. -/
theorem bufG_end {d : Nat} {x : GArgs V R} {F : SepProp} {ra : Int64} {t st : MachineData} {a : Int64} (ha : GiveUp a) (h14 : st.regs.r14 = t.regs.r14)
    (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ F) : (applyBG V mk entry regs B Bout bacc).Outcome d x F ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

end ConLecheX86.F2.Prove.F1.Gap
