import X86WP.Mech.Conseq

open Kraken.X64

namespace ConLecheX86.Compose.Bridge

open X86WP X86WP.Mech X86WP.Heap X86WP.Heap.SepProp
open Std Std.ExtHashMap

variable {α β : Type}

/-- **`Meets.refine` with the `res` read from the post**: the old contract's post with the frame gives the new
post AND the new `res`. -/
theorem Contract.Meets.refine_post [XHost] {c1 : Contract α} {c2 : Contract β} {d : Nat} {entry : Int64}
    (h : c1.Meets d entry)
    (hpre : ∀ (y : β) (t : MachineData) (m : Mem 64) (R : SepProp), c2.args y t.noMem →
      c2.acc y t.noMem → m ⊨ c2.pre y t.noMem ∗ R →
      ∃ (x : α) (F : SepProp), (c2.pre y t.noMem ⊢ c1.pre x t.noMem ∗ F) ∧ c1.args x t.noMem ∧
        c1.acc x t.noMem ∧
        (∀ s, c1.res x t.noMem s → c1.post x t.noMem s ∗ F ⊢
          (⟨fun hp => (c2.post y t.noMem s).holds hp ∧ c2.res y t.noMem s⟩ : SepProp)) ∧
        (∀ a s, c1.ends x t.noMem a s → c2.ends y t.noMem a s)) :
    c2.Meets d entry := by
  intro y R ra t hcall hargs hacc hstk
  obtain ⟨hal, hdf, hm⟩ := hcall
  have hsat : t.dmem ⊨ c2.pre y t.noMem ∗ R := satisfies_of_sep_right (sep_mono (fun _ h => h)
    (fun _ h => satisfies_of_sep_right h) hm)
  obtain ⟨x, F, hpe, hxa, hxacc, hpo, hends⟩ := hpre y t t.dmem R hargs hacc hsat
  have e1 : c2.pre y t.noMem ∗ R ⊢ c1.pre x t.noMem ∗ (F ∗ R) := by
    rw [← sepConj_assoc]; exact sepConj_mono_left hpe
  refine h.use (x := x) (R := F ∗ R) ⟨hal, hdf, sep_mono (fun _ h => h)
    (fun _ h => sep_mono (fun _ h => h) (fun _ h => SepProp.Satisfies.mono e1 h) h) hm⟩ hxa hxacc hstk ?_
  intro st ho
  apply Eventually.done
  rcases ho with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, hr⟩ | ⟨he, hany⟩
  · have e2 : c1.post x t.noMem st.data.noMem ∗ (F ∗ R) ⊢
        (⟨fun hp => (c2.post y t.noMem st.data.noMem).holds hp ∧ c2.res y t.noMem st.data.noMem⟩ : SepProp) ∗ R := by
      rw [← sepConj_assoc]; exact sepConj_mono_left (hpo _ hr)
    have hmem2 := sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
      (fun _ h => SepProp.Satisfies.mono e2 h) h) hmem
    have hres : c2.res y t.noMem st.data.noMem := by
      have hm3 := hmem2
      unfold Std.ExtHashMap.sep at hm3
      obtain ⟨_, _, _, _, _, hb⟩ := hm3
      obtain ⟨_, _, _, _, _, hb2⟩ := hb
      obtain ⟨_, ⟨_, _, _, _, ⟨_, hq⟩, _⟩, _⟩ := hb2
      exact hq
    have e3 : (⟨fun hp => (c2.post y t.noMem st.data.noMem).holds hp ∧ c2.res y t.noMem st.data.noMem⟩ :
        SepProp) ∗ R ⊢ c2.post y t.noMem st.data.noMem ∗ R :=
      sepConj_mono_left (fun _ hq => hq.1)
    refine Or.inl ⟨hpc, ⟨h1, h2, h3, sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
      (fun _ h => SepProp.Satisfies.mono e3 h) h) hmem2⟩, hk, hres⟩
  · refine Or.inr ⟨hends _ _ he, SepProp.Satisfies.mono ?_ hany⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)

end ConLecheX86.Compose.Bridge
