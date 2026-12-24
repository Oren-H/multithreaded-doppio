import ConLecheX86.F2.Prove.Walk.WholeCall
import X86WP.Heap.LendContract

open Kraken.X64

open X86WP X86WP.Mech X86WP.Heap SepProp

namespace ConLecheX86.F2.Prove.Walk.Whole

variable [XHost] {α : Type}

theorem meetsW_lend {c : Contract α} {X : α → SepProp → Int64 → MachineData → MachineState → Prop} {d : Nat} {e : Int64} (hc : MeetsW c X d e)
    (Own Lent Q : α → MachineData → SepProp) (Q' : α → MachineData → MachineData → SepProp)
    (hlend : ∀ x t, Lends (Own x t) (Lent x t)) (hpre : ∀ x t, Lent x t ∗ Q x t ⊢ c.pre x t) (hpost : ∀ x t s, c.post x t s ⊢ Q' x t s ∗ anyHeap) (hnoro : ∀ x t s, SepProp.NoRO (Q' x t s))
    (P : α → Int64 → MachineData → MachineState → Prop) (Qx : α → Int64 → MachineData → SepProp)
    (hX : ∀ (x : α) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState), X x R ra t st → P x ra t st ∧ (st.data.dmem ⊨ Qx x ra t ∗ (anyHeap ∗ R)))
    (hnx : ∀ x ra t, SepProp.NoRO (Qx x ra t)) :
    MeetsW (lendC c Own Q Q') (fun x R ra t st => P x ra t st ∧ (st.data.dmem ⊨ Own x t.noMem ∗ (Qx x ra t ∗ R))) d e := by
  intro x R ra t hcall hargs hacc hstk
  obtain ⟨hstart, hdrop, hback⟩ := Lend.core_frame (Own := Own x t.noMem) (Lent := Lent x t.noMem) (Q := Q x t.noMem) (R := R) (hlend x t.noMem)
  let R'' := Lend.lendFrame (Own x t.noMem) R
  obtain ⟨hal, hdf, hm⟩ := hcall
  have hcall' : Kraken.X64.SysV.Call d (Satisfies (c.pre x t.noMem ∗ R'')) ra t := by
    refine ⟨hal, hdf, ?_⟩
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun m0 h0 => ?_) h) hm
    exact Satisfies.mono (sepConj_mono_left (hpre x t.noMem)) (hstart m0 h0)
  refine Runs.mono (hc x R'' ra t hcall' hargs hacc hstk) fun st hout => ?_
  rcases hout with (⟨hpc, ⟨hrsp, hdf', hsaved, hmem⟩, hkept, hres⟩ | ⟨hends, hend⟩) | hx
  · refine Or.inl (Or.inl ⟨hpc, ⟨hrsp, hdf', hsaved, ?_⟩, hkept, hres⟩)
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun m h1 => ?_) h) hmem
    have h2 := Satisfies.mono (sepConj_mono_left (hpost x t.noMem st.data.noMem)) h1
    rw [sepConj_assoc] at h2
    exact hback m _ (hnoro x t.noMem st.data.noMem) (Satisfies.drop_mid h2)
  · exact Or.inl (Or.inr ⟨hends, hdrop _ _ hend⟩)
  · obtain ⟨hp, hm'⟩ := hX x R'' ra t st hx
    refine Or.inr ⟨hp, ?_⟩
    rw [← sepConj_assoc]
    exact hback _ _ (hnx x ra t) (Satisfies.drop_mid hm')

end ConLecheX86.F2.Prove.Walk.Whole
