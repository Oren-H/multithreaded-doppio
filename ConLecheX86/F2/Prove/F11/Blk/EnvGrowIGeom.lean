import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.Prove.F11.Blk.ArmBridge
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Blk (EnvGrowImg)

namespace ConLecheX86.F2.Prove.F11.Blk

variable [XHost]

/-- **The close's ENV growth from `IGeom`** at the concrete tier and link. -/
theorem envGrowImg_of_igeom {W : KView} {Kn : EnvV → Nat → Bool → KnotH} {I : IndCtx RState}
    {hI : I = indCtxK Kn I.checkConstantVal false}
    {hN : ∀ S B x, SepProp.NoRO (KCells (KView.withEnv W) S B x)}
    {x x' : KImg (Drv.tierE W Kn I hI hN).V} (h : IGeom (Drv.tierE W Kn I hI hN) x x') :
    EnvGrowImg ((Drv.envLinkE W).img x.env) ((Drv.envLinkE W).img x'.env) :=
  h.2.2.2.2

end ConLecheX86.F2.Prove.F11.Blk
