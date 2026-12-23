import ConLecheX86.Prove.F9.ClCheckCap
import ConLecheX86Text.Checker3C16
import ConLecheX86.Prove.F9.PartFrontOutE

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.F9.ClCheckCap

open ConLecheX86.Prove.F9.ClCheck (zbytes padOf zb_region pre_frame pre_frame2 keep_tail ret_tail drop_two wr_at
  addr_boot addr_zero ArgCells Gaps saved0 exitCells_def exit_cells_open block0 carve boot_of_ult wr_from callPre_def
  BootOK Wof Lof ArgCellsOf RO3 GrantAcc cuts Cut ExitsAt exit_cont wbase_aligned)

open ConLecheX86.Check (CallArgs ClaimAcc PureAccepts callPre bytesOf SliceOk)
open ConLecheX86.Prove.F9.Top

variable [XHost]

open ConLecheX86.Prove.Exit (GiveUpAt Saved ExitCells)
open ConLecheX86.Prove.F9.Decl (room StackCells)
open ConLecheX86.Prove.F9.Flush (FlushI)

/-- `FrontOutE` with its entry state read only through `rsp` (`FrontOutR`'s twin). -/
def FrontOutRE (I : ConLecheX86.Prove.F9.Decl.Iface) (E : I.G → Prop) (b pb : ByteArray) (S B lo r : BitVec 64) : SepProp :=
  ∃∗ q : FrontGhost I,
    ⌜(I.P.front b pb = .ok (q.σ0, q.rs) ∧ ConLecheX86.Prove.F9.Decl.DeclShape q.d ∧ q.os.length < 2 ^ 32 ∧
      ConLecheX86.Prove.F9.Decl.RecsV I q.d q.os q.rs ∧ (∀ r ∈ q.rs, I.Live q.σ0 r) ∧ I.LoOK q.g0 lo ∧
      ConLecheX86.Prove.F9.Decl.AccD I S B q.d ∧ RdOK q.ob (4 * q.os.length)) ∧ E q.g0⌝ ∗
    ((ConLecheX86.Prove.F9.Decl.Cells I S B q.d q.σ0 q.g0 ∗ ConLecheX86.Prove.F9.Decl.OrderCells S q.ob q.os) ∗
      memRegion lo (r.toNat - lo.toNat))

theorem frontOutE_eq {I : ConLecheX86.Prove.F9.Decl.Iface} {E : I.G → Prop} {b pb : ByteArray}
    {S B lo : BitVec 64} {t : MachineData} :
    FrontOutE I E b pb S B lo t = FrontOutRE I E b pb S B lo t.regs.rsp.toBitVec := rfl

end ConLecheX86.Prove.F9.ClCheckCap
