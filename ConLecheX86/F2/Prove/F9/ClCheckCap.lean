import ConLecheX86.Prove.F9.ClCheckCap
import ConLecheX86.F2.Prove.F9.ClCheck

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F9.ClCheckCap

open ConLecheX86.Prove.F9.ClCheck (zbytes padOf zb_region pre_frame pre_frame2 keep_tail ret_tail drop_two wr_at
  addr_boot addr_zero ArgCells saved0 exitCells_def exit_cells_open carve boot_of_ult wr_from callPre_def
  BootOK Wof Lof ArgCellsOf RO3 GrantAcc cuts Cut ExitsAt exit_cont wbase_aligned)
open ConLecheX86.F2.Prove.F9.ClCheck (Gaps block0)
open ConLecheX86.Prove.F9.ClCheckCap (code FrontOutT frontOut_eq any2)

open ConLecheX86.Check (CallArgs ClaimAcc PureAccepts callPre bytesOf SliceOk)
open ConLecheX86.Prove.F9.Top

variable [XHost]

open ConLecheX86.Prove.Exit (GiveUpAt Saved ExitCells)
open ConLecheX86.Prove.F9.Decl (room StackCells)
open ConLecheX86.Prove.F9.Flush (FlushI)

omit [XHost] in
/-- After the layout call: the arena cells handed back move beside the rest of the zero bytes. -/
theorem rejoin {C2 AZ EO EC CR ZR F3 R : SepProp} :
    (C2 ∗ (AZ ∗ EO)) ∗ (EC ∗ (CR ∗ ((ZR ∗ F3) ∗ R))) ⊢ (C2 ∗ EO) ∗ (EC ∗ (CR ∗ (((AZ ∗ ZR) ∗ F3) ∗ R))) := by
  xent

end ConLecheX86.F2.Prove.F9.ClCheckCap
