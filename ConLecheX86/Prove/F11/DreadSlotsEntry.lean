import ConLecheX86.Prove.F11.DreadSlotsCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s ihWords SlotFits)

namespace ConLecheX86.Prove.F11.Dread.SlotsProof

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread ConLecheX86.Prove.F11.Dread.SlotsModel
open ConLecheX86.Prove.F11.Code.IbClassReadSlots (code)

set_option linter.unusedVariables false

/-- **The stack area at the entry**, the frame's variable words given values. -/
theorem frame_vars {lo r : BitVec 64} (h : lo.toNat + 136 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) ⊢ ∃∗ g : VC,
      (memRegion (r - 136#64) 8 ∗ memRegion (r - 136#64 + 8#64) 8 ∗ memRegion (r - 136#64 + 16#64) 8 ∗
        memRegion (r - 136#64 + 24#64) 8 ∗ memRegion (r - 136#64 + 32#64) 8 ∗ memRegion (r - 136#64 + 40#64) 8 ∗
        memRegion (r - 136#64 + 104#64) 8 ∗ memRegion (r - 136#64 + 112#64) 8 ∗
        memRegion (r - 136#64 + 120#64) 8 ∗ memRegion (r - 136#64 + 128#64) 8 ∗
        memRegion lo ((r - 136#64).toNat - lo.toNat)) ∗
      (((r - 136#64 + 48#64) ↦₆₄ g.c48) ∗ ((r - 136#64 + 56#64) ↦₆₄ g.c56) ∗
        ((r - 136#64 + 64#64) ↦₆₄ g.c64) ∗ ((r - 136#64 + 72#64) ↦₆₄ g.c72) ∗
        ((r - 136#64 + 80#64) ↦₆₄ g.c80) ∗ ((r - 136#64 + 88#64) ↦₆₄ g.c88) ∗
        ((r - 136#64 + 96#64) ↦₆₄ g.c96)) := by
  rw [frame136 h]
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono (memRegion_eight _) (sepConj_mono (memRegion_eight _)
      (sepConj_mono (memRegion_eight _) (sepConj_mono (memRegion_eight _) (sepConj_mono (memRegion_eight _)
        (sepConj_mono (memRegion_eight _) (sepConj_mono_left (memRegion_eight _)))))))))))))) ?_
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine sepExists_elim fun v96 => sepExists_elim fun v88 => sepExists_elim fun v80 => sepExists_elim fun v72 =>
    sepExists_elim fun v64 => sepExists_elim fun v56 => sepExists_elim fun v48 => ?_
  refine entails_trans ?_ (sepExists_intro ⟨v48, v56, v64, v72, v80, v88, v96⟩)
  dsimp only
  xent

variable (T : TierI) [XHost]

end ConLecheX86.Prove.F11.Dread.SlotsProof
