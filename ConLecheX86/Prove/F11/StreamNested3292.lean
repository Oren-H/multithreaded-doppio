import ConLecheX86.Prove.F11.WalkArena
import ConLecheX86Text.F11Stream1
import ConLecheX86.Prove.F11.G4.RecsIC32283
import ConLecheX86.Prove.F11.Blk.RbLoopsLib

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.StreamNested32

open ConLecheX86.Prove.F11

set_option linter.unusedSectionVars false

variable (T : TierI) [XHost] (FR : Store → RO → BitVec 64 → TargetMajor → Nat → Prop)

section EntHelp

variable {T}

end EntHelp

omit [XHost] in
/-- The u32 chunks are read-only plain cells. -/
theorem roPlain_cells32 : ∀ R32 : Dgen.RO32, ROPlain (Dgen.ROCells32 R32)
  | [] => ROPlain.emp
  | c :: R32 => (Blk.RbLoops.roPlain_words32RO c.1 c.2).sepConj (roPlain_cells32 R32)

omit [XHost] in
/-- The u32 chunks hold of one heap at most. -/
theorem exact_cells32 : ∀ R32 : Dgen.RO32, Exact (Dgen.ROCells32 R32)
  | [] => Exact.emp
  | c :: R32 => (Blk.RbLoops.exact_words32RO c.1 c.2).sepConj (exact_cells32 R32)

omit [XHost] in
/-- **A second copy of the u32 chunks.** -/
theorem dup32 {R32 : Dgen.RO32} {P F : SepProp} (hP : P ⊢ Dgen.ROCells32 R32 ∗ F) :
    P ⊢ Dgen.ROCells32 R32 ∗ Dgen.ROCells32 R32 ∗ F := by
  refine SepProp.entails_trans hP ?_
  refine SepProp.entails_trans (sepConj_mono_left (Lend.dup (roPlain_cells32 R32))) ?_
  xent

omit [XHost] in
/-- **Two copies of the u32 chunks are one.** -/
theorem merge32 {R32 : Dgen.RO32} {P F : SepProp} (hP : P ⊢ Dgen.ROCells32 R32 ∗ Dgen.ROCells32 R32 ∗ F) :
    P ⊢ Dgen.ROCells32 R32 ∗ F := by
  refine SepProp.entails_trans hP ?_
  refine SepProp.entails_trans ?_ (sepConj_mono_left (exact_cells32 R32).merge)
  xent

variable (FR32 : Store → RO → Dgen.RO32 → BitVec 64 → TargetMajor → Nat → Prop)

end ConLecheX86.Prove.F11.StreamNested32
