import ConLecheX86.Prove.F11.Blk.InstallIBCallCM202
import ConLecheX86.Prove.F11.Blk.InstallIBFrame
import ConLecheX86.Prove.F11.StreamRO

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Blk.IIns

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Blk
open ConLecheX86.Prove.F11.Blk.Part202

set_option linter.unusedSectionVars false

variable [XHost] {W : KView} {K : EnvV → Nat → Bool → KnotH} {I : IndCtx RState}
  {hI : I = indCtxK K I.checkConstantVal false}
  {hN : ∀ S B x, SepProp.NoRO (KCells (KView.withEnv W) S B x)}

theorem ro_eqB {R : RO} {b : BitVec 64} {rec : List (BitVec 64)} (h : InRO R b rec) :
    (ROCells R ∗ (b ↦₆₄ᵣ* rec)) = ROCells R :=
  SepProp.Entails.antisymm (ro_give h) (ro_take h)

/-- The cells of a one-record write list. -/
theorem wrCells_one (a : BitVec 64) (es : List (BitVec 64)) :
    WRCells [(a, es)] = (a ↦₆₄* es) := by
  simp only [WRCells, SepProp.sepConj_emp]
