import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.InstallBlockText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt RdOK WrOK)
open ConLeche ConLecheX86.Model
open ConLecheX86.Prove.Store (StoreImg2 StoreImgOK2 StoreCells2 StoreAcc2 HotCells HotCellsApp2 HotCellsLam2 HotCellsPi2)
open ConLecheX86.Prove.Env
open ConLecheX86.Prove.Env.Block (chainOffs nameAt BlockAt Fresh envAfter blockTabs instAll WkSlots LitView
  WkLitNames hsl_wk chainOffs_length)
open ConLecheX86.Prove.Env.LitRes (litSlots hsl)
open ConLecheX86.F2.Prove.Env.InstallBlock (Args ArgsOK blockMC cells env_install_block_meets)

namespace ConLecheX86.F2.Prove.Env.InstallBlock

variable [XHost]

theorem env_install_block_meets_view {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.env_install_block k)
    {dg : Nat} (hdg : dg + 16 < 2 ^ 64)
    (hlit : ConLecheX86.F2.Prove.Env.LitRes.litResC.Meets dg (Kraken.Labels.label! "env_lit_res")) :
    blockC.Meets (dg + 16) (Kraken.Labels.label! "env_install_block") :=
  blockC_of_blockMC (env_install_block_meets hk hdg hlit)

end ConLecheX86.F2.Prove.Env.InstallBlock
