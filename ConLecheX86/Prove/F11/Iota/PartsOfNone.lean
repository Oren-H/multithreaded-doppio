import ConLecheX86.Prove.F11.Iota.PartsOfCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ConLecheX86.Prove.F11.Iota.PartsOf

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

variable [XHost] (T : TierI)

/-! ## The frame's cells as plain regions -/

/-- The frame's ten cells as plain 8-byte regions (each local by its own entailment). -/
theorem frameP_cells {ra : Int64} {t : MachineData} (b : BitVec 64) (c0 c1 c2 c3 c4 : SepProp)
    (hc0 : c0 ⊢ memRegion b 8) (hc1 : c1 ⊢ memRegion (b + 8#64) 8) (hc2 : c2 ⊢ memRegion (b + 16#64) 8)
    (hc3 : c3 ⊢ memRegion (b + 24#64) 8) (hc4 : c4 ⊢ memRegion (b + 32#64) 8) :
    FrameP ra t b c0 c1 c2 c3 c4 ⊢ memRegion (b + 72#64) 8 ∗ memRegion (b + 64#64) 8 ∗
      memRegion (b + 56#64) 8 ∗ memRegion (b + 48#64) 8 ∗ memRegion (b + 40#64) 8 ∗
      memRegion (b + 32#64) 8 ∗ memRegion (b + 24#64) 8 ∗ memRegion (b + 16#64) 8 ∗
      memRegion (b + 8#64) 8 ∗ memRegion b 8 := by
  simp only [FrameP]
  exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono hc4 (sepConj_mono hc3
        (sepConj_mono hc2 (sepConj_mono hc1 hc0))))))))

/-! ## The shared tail `b7` -/

/-! ## The region of the cut `.none` -/

end ConLecheX86.Prove.F11.Iota.PartsOf
