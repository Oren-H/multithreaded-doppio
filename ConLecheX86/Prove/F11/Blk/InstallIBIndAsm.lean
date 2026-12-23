import ConLecheX86.Prove.F11.Blk.InstallIBModel
import ConLecheX86.Prove.F11.Blk.InstallIBMeas
import ConLecheX86.Prove.F11.Blk.InstallIBEntry
import ConLecheX86.Prove.F11.Blk.IndAsmIface
import ConLecheX86.Prove.F11.Blk.InstallIBCallCM202
import ConLecheX86.Prove.F11.Blk.InstallIBOvlB1
import ConLecheX86.Prove.F11.Tbl.Contracts
import ConLecheX86.Prove.F11.Tier
import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F11.G0.Contracts2
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F11.WalkArena
import ConLecheX86.M4b.Proof.Install
import X86WP.Mech.Conseq
import ConLecheX86.Prove.F11.Blk.BandHmemC
import ConLecheX86.Prove.F11.Blk.InstallIBBumpCaps

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

set_option linter.unusedSectionVars false

namespace ConLecheX86.Prove.F11.Blk.IIns

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Blk

/-! ## List surgery: one descriptor of the DL words replaced -/

/-! ## Word lists in memory -/

/-! ## The region -/

variable [XHost] {W : KView} {K : EnvV → Nat → Bool → KnotH} {I : IndCtx RState}
  {hI : I = indCtxK K I.checkConstantVal false}
  {hN : ∀ S B x, SepProp.NoRO (KCells (KView.withEnv W) S B x)}
