import ConLecheX86.F2.Prove.F9.ArmsBridgeEnv
import ConLecheX86.F2.Prove.Env.InstallVW
import ConLecheX86.F2.Compose.OuterKeep
import ConLecheX86.F2.Compose.OuterF11
import ConLecheX86.F2.Compose.Views
import ConLecheX86.Prove.Env.BlockFold
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.F2.Prove.F9.IfaceWhole
open ConLecheX86.Prove.F9.IfaceWhole (AccW)

namespace ConLecheX86.F2.Compose.Supply.InstCells

open ConLecheX86.F2.Prove.F9.Arms.Whole ConLecheX86.F2.Prove.F9.Arms.BridgeEnv
open ConLecheX86.F2.Prove.View (WholeCells wEnvCells keptLitRestW keptCellsW)
open ConLecheX86.Prove.Store (StoreCells2 StoreImgOK2 StoreAcc2 StoreImg2)
open ConLecheX86.Prove.Env (EnvCells EnvAcc EnvImg)
open ConLecheX86.F2.Prove.Env.InstallBlock (vcells)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd)

variable [XHost] {L2 : Lim2} (O : Outer L2)

/-- **The layout after an install wrapper returns**: the store image and the ENV image the view's post leaves,
the new word at `S + 704`, the other tables UNCHANGED (the wrappers do not read or write them), and the ENV
ghost offset list grown by the old top, as `quotAfter` grows it (`EnvImg.off` is not in `EnvCells`, and the
installed state's `EnvOKW` / `NewAtW` ask the new offset). -/
def instAfter (g : DG O) (img2 : StoreImg2) (e2 : EnvImg) (lr' : BitVec 64) (o' : O.O) : DG O :=
  ⟨⟨img2, g.w.tv, { e2 with off := g.w.env.off ++ [g.w.env.et] }, { g.w.kept with lr := lr' }, g.w.hs⟩,
    g.lim, g.phi, o'⟩

theorem outer_inst {O' : Outer L2}
    (hK : ConLecheX86.F2.Compose.OuterAll.KeepAcross O' ConLecheX86.F2.Compose.OuterAll.PinsSame)
    (S B : BitVec 64) {σ σ' : St L2} {c : CInfoH} (o : O'.O)
    (hi : installH (CW L2) c σ = .ok ((), σ')) :
    ∃ o' : O'.O, O'.grows σ o σ' o' ∧ (O'.cells S B σ o ⊢ O'.cells S B σ' o') :=
  hK S B σ σ' o (ConLecheX86.F2.Compose.OuterAll.installH_same hi)

end ConLecheX86.F2.Compose.Supply.InstCells
