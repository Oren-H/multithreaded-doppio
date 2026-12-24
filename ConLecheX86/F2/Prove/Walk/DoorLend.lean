import ConLecheX86.F2.Prove.Walk.DoorAgain
import X86WP.Heap.LendContract

open Kraken.X64

open Std Std.ExtHashMap
open X86WP X86WP.Mech X86WP.Heap SepProp

namespace ConLecheX86.F2.Prove.Walk.Whole

variable {α : Type} [XHost]

theorem MeetsW.refine_res {β : Type} {c1 : Contract α} {c2 : Contract β} {X1 : α → SepProp → Int64 → MachineData → MachineState → Prop} {X2 : β → SepProp → Int64 → MachineData → MachineState → Prop}
    {d : Nat} {e : Int64} (h : MeetsW c1 X1 d e)
    (hpre : ∀ (y : β) (t : MachineData) (m : Mem 64) (R : SepProp), c2.args y t.noMem → c2.acc y t.noMem → m ⊨ c2.pre y t.noMem ∗ R →
      ∃ (x : α) (F : SepProp), (c2.pre y t.noMem ⊢ c1.pre x t.noMem ∗ F) ∧ c1.args x t.noMem ∧ c1.acc x t.noMem ∧
        (∀ s, c1.res x t.noMem s → c1.post x t.noMem s ∗ F ⊢ c2.post y t.noMem s) ∧ (∀ s, c1.res x t.noMem s → c2.res y t.noMem s) ∧ (∀ a s, c1.ends x t.noMem a s → c2.ends y t.noMem a s) ∧
        (∀ ra st, X1 x (F ∗ R) ra t st → X2 y R ra t st)) : MeetsW c2 X2 d e := by
  intro y R ra t hcall hargs hacc hstk
  obtain ⟨hal, hdf, hm⟩ := hcall
  have hsat : t.dmem ⊨ c2.pre y t.noMem ∗ R := satisfies_of_sep_right (Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => satisfies_of_sep_right h) hm)
  obtain ⟨x, F, hpe, hxa, hxacc, hpo, hres, hends, hX⟩ := hpre y t t.dmem R hargs hacc hsat
  have e1 : c2.pre y t.noMem ∗ R ⊢ c1.pre x t.noMem ∗ (F ∗ R) := by rw [← sepConj_assoc]; exact sepConj_mono_left hpe
  refine Runs.mono (h x (F ∗ R) ra t ⟨hal, hdf, Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Satisfies.mono e1 h) h) hm⟩ hxa hxacc hstk) fun st ho => ?_
  rcases ho with (⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, hr⟩ | ⟨he, hany⟩) | hx
  · refine Or.inl (Or.inl ⟨hpc, ⟨h1, h2, h3, Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Satisfies.mono ?_ h) h) hmem⟩, hk, hres _ hr⟩)
    rw [← sepConj_assoc]; exact sepConj_mono_left (hpo _ hr)
  · refine Or.inl (Or.inr ⟨hends _ _ he, Satisfies.mono ?_ hany⟩)
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)
  · exact Or.inr (hX ra st hx)

theorem MeetsW.resPost {c : Contract α} {X : α → SepProp → Int64 → MachineData → MachineState → Prop} {d : Nat} {e : Int64} (h : MeetsW c X d e) :
    MeetsW { c with post := fun x t s => ⌜c.res x t s⌝ ∗ c.post x t s } X d e := by
  intro x R ra t hcall hargs hacc hstk
  refine Runs.mono (h x R ra t hcall hargs hacc hstk) fun st ho => ?_
  rcases ho with (⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, hr⟩ | he) | hx
  · exact Or.inl (Or.inl ⟨hpc, ⟨h1, h2, h3, Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Satisfies.mono (sepConj_mono_left (pure_intro hr)) h) h) hmem⟩, hk, hr⟩)
  · exact Or.inl (Or.inr he)
  · exact Or.inr hx

theorem MeetsW.lend {c : Contract α} {up : α → MachineData → α → MachineData → Prop} {B : Int64} {d : Nat} {e : Int64} (hc : MeetsW c (Again c d up B) d e)
    (Own Lent Q : α → MachineData → SepProp) (Q' : α → MachineData → MachineData → SepProp) (hlend : ∀ x t, Lends (Own x t) (Lent x t)) (hpre : ∀ x t, Lent x t ∗ Q x t ⊢ c.pre x t)
    (hpost : ∀ x t s, c.post x t s ⊢ Q' x t s ∗ anyHeap) (hnoro : ∀ x t s, SepProp.NoRO (Q' x t s)) (hdrop : ∀ x t, c.pre x t ⊢ Q x t ∗ anyHeap) (hQ : ∀ x t, SepProp.NoRO (Q x t))
    (hown : ∀ x t y s, up x t y s → Own x t.noMem = Own y s.noMem) : MeetsW (lendC c Own Q Q') (Again (lendC c Own Q Q') d up B) d e := by
  intro x R ra t hcall hargs hacc hstk
  obtain ⟨hstart, hend, hback⟩ := Lend.core_frame (Own := Own x t.noMem) (Lent := Lent x t.noMem) (Q := Q x t.noMem) (R := R) (hlend x t.noMem)
  obtain ⟨hal, hdf, hm⟩ := hcall
  have hcall' : Kraken.X64.SysV.Call d (Satisfies (c.pre x t.noMem ∗ Lend.lendFrame (Own x t.noMem) R)) ra t :=
    ⟨hal, hdf, Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun m0 h0 => Satisfies.mono (sepConj_mono_left (hpre x t.noMem)) (hstart m0 h0)) h) hm⟩
  refine Runs.mono (hc x _ ra t hcall' hargs hacc hstk) fun st ho => ?_
  rcases ho with (⟨hpc, ⟨hrsp, hdf', hsaved, hmem⟩, hkept, hres⟩ | ⟨hends, hany⟩) | ⟨y, hup, hpc, hsp, hsv, ⟨hal', hdf', hm'⟩, ha, hac, hstk'⟩
  · refine Or.inl (Or.inl ⟨hpc, ⟨hrsp, hdf', hsaved, ?_⟩, hkept, hres⟩)
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun m h1 => ?_) h) hmem
    have h2 := Satisfies.mono (sepConj_mono_left (hpost x t.noMem st.data.noMem)) h1
    rw [sepConj_assoc] at h2
    exact hback m _ (hnoro x t.noMem st.data.noMem) (Satisfies.drop_mid h2)
  · exact Or.inl (Or.inr ⟨hends, hend _ _ hany⟩)
  · refine Or.inr ⟨y, hup, hpc, hsp, hsv, ⟨hal', hdf', ?_⟩, ha, hac, hstk'⟩
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun m h1 => ?_) h) hm'
    have h2 := Satisfies.mono (sepConj_mono_left (hdrop y st.data.noMem)) h1
    rw [sepConj_assoc] at h2
    have h3 := hback m _ (hQ y st.data.noMem) (Satisfies.drop_mid h2)
    rwa [hown x t y st.data hup] at h3

end ConLecheX86.F2.Prove.Walk.Whole
