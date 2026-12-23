import ConLecheX86.Prove.F11.Blk.RbLoopsLib
import ConLecheX86.Prove.F11.DgenSpec

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.F11.Dgen (RO32 ROCells32 ROAcc32 InRO32)

namespace ConLecheX86.Prove.F11.StreamRO32

/-- **A copy of a run of the u32 chunks**, the chunks staying whole. -/
theorem ro32_take {R32 : RO32} {a : BitVec 64} {ws : List (BitVec 32)} (h : InRO32 R32 a ws) :
    ROCells32 R32 ⊢ ROCells32 R32 ∗ (a ↦₃₂ᵣ* ws) := by
  induction R32 with
  | nil => obtain ⟨c, hc, -⟩ := h; cases hc
  | cons c R ih =>
    obtain ⟨c', hc', o, rfl, hl, hr⟩ := h
    simp only [ROCells32]
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact entails_trans (sepConj_mono_left (Blk.RbLoops.ro32_take _ _ o ws hl hr.symm))
        (Entails.of_eq (by ac_rfl))
    · exact entails_trans (sepConj_mono_right (ih ⟨c', hc', o, rfl, hl, hr⟩)) (Entails.of_eq (by ac_rfl))

/-- **A copy of a run of the u32 chunks given back.** -/
theorem ro32_give {R32 : RO32} {a : BitVec 64} {ws : List (BitVec 32)} (h : InRO32 R32 a ws) :
    ROCells32 R32 ∗ (a ↦₃₂ᵣ* ws) ⊢ ROCells32 R32 := by
  induction R32 with
  | nil => obtain ⟨c, hc, -⟩ := h; cases hc
  | cons c R ih =>
    obtain ⟨c', hc', o, rfl, hl, hr⟩ := h
    simp only [ROCells32]
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact entails_trans (Entails.of_eq (by ac_rfl))
        (sepConj_mono_left (Blk.RbLoops.ro32_give _ _ o ws hl hr.symm))
    · exact entails_trans (Entails.of_eq (by ac_rfl)) (sepConj_mono_right (ih ⟨c', hc', o, rfl, hl, hr⟩))

/-- The u32 chunks with a copy of one of their runs are the chunks (`StreamRecsCheck.ro_eq`'s u32 form). -/
theorem ro_eq32 {R32 : RO32} {a : BitVec 64} {ws : List (BitVec 32)} (h : InRO32 R32 a ws) :
    (ROCells32 R32 ∗ (a ↦₃₂ᵣ* ws)) = ROCells32 R32 :=
  SepProp.ext (funext fun hh => propext ⟨fun x => ro32_give h hh x, fun x => ro32_take h hh x⟩)

end ConLecheX86.Prove.F11.StreamRO32
