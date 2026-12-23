import ConLecheX86.Prove.F11.Blk.InstallIBModel
import ConLecheX86.Prove.F11.Blk.InstallIBMeas
import ConLecheX86.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F11.Blk.InstallIBStep
import ConLecheX86.Prove.F11.Blk.IndBand
import ConLecheX86.Prove.F11.Blk.InstallIBCtorB

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

set_option linter.unusedSectionVars false

namespace ConLecheX86.Prove.F11.Blk.IIns.Asm

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Blk

variable [XHost] {W : KView} {K : EnvV → Nat → Bool → KnotH} {I : IndCtx RState}
  {hI : I = indCtxK K I.checkConstantVal false}
  {hN : ∀ S B x, SepProp.NoRO (KCells (KView.withEnv W) S B x)}

def ovlP : Program := ⸨prog|
  movq %rax, %rdi
  callq ovl_push⸩

end ConLecheX86.Prove.F11.Blk.IIns.Asm
