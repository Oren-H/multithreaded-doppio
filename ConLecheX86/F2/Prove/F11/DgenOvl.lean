import ConLecheX86.F2.Prove.F11.DgenOvlLaw
import ConLecheX86.F2.Prove.F11.Blk.IndDeclOvl112
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2
open ConLecheX86.Prove.Env (EnvImg EnvCells COVL)

namespace ConLecheX86.F2.Prove.F11.Dgen.Ovl

variable [XHost]

/-- **`OvlCellT` at `Drv.tierE`**: the count cell out of the tier's `KCells` (`Blk.kCells_ovl`), the count the
length of the view's overlay (`Blk.ovl_len`), at most `COVL = 2^20` (`Blk.ovl_le`). -/
theorem ovlCellT_tierE (W : ConLecheX86.F2.Prove.F7.KView) (Kn : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK Kn I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)) :
    ConLecheX86.F2.Prove.F11.Dgen.Ovl.OvlCellT (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN) := by
  intro fe x σ hrep
  refine ⟨?_, fun S B => ⟨ConLecheX86.F2.Prove.F11.Blk.kCellsNoOvl W Kn I hI hN S B x, ?_⟩⟩
  · have h1 := ConLecheX86.F2.Prove.F11.Blk.ovl_le hrep
    rw [← ConLecheX86.F2.Prove.F11.Blk.ovl_len hrep] at h1
    unfold COVL at h1
    omega
  · rw [ConLecheX86.F2.Prove.F11.Blk.kCells_ovl, ConLecheX86.F2.Prove.F11.Blk.ovl_len hrep]

end ConLecheX86.F2.Prove.F11.Dgen.Ovl
