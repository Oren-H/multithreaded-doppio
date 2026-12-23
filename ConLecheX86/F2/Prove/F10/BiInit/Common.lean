import ConLecheX86.F2.Prove.F10.BiInit.Defs

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F10.BiInit

variable [XHost]

/-- **An end at `cl_exhausted`**: the give-up form, any heap and the frame. -/
theorem bi_exh {T : BiTabs} {x : Args T} {R : SepProp} {ra : Int64} {t st : MachineData} {A C : SepProp}
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ A ∗ (C ∗ R)) :
    (biInitC T).Outcome 48 x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ := by
  refine Or.inr ⟨⟨⟨Or.inr (Or.inr rfl), h14, h15, hdf, hkept⟩, rfl⟩, ?_⟩
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

end ConLecheX86.F2.Prove.F10.BiInit
