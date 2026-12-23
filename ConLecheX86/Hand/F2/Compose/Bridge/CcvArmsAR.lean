import ConLecheX86.F2.Compose.Bridge.CcvArmsA
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.F2.Prove.F9.IfaceWhole
open ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Store (StoreCells2 StoreImgOK2 StoreAcc2 StoreImg2 HotCells HotCellsApp2 T1MCells T2MCells)
open ConLecheX86.F2.Prove.F5.Read (RdArgs RdCells hasLooseBVarInC)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc)
open ConLecheX86.F2.Prove.View (WholeCells)
namespace ConLecheX86.F2.Compose.Bridge.CcvArmsA
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge
variable [XHost] {L2 : ConLecheX86.Model.Lim2} (O : Outer L2)
open X86WP X86WP.Heap SepProp ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
set_option maxRecDepth 16384 in
set_option maxRecDepth 8192 in
/-- R copy of `amC_post_intro` (the marking resolve step). -/
theorem amC_post_introR [XHost] {α β : Type} {A : ArmsIR} {sig : ASigR A α β}
    {m : AArgsR A α → Except Exit (β × DS A.C)}
    {y : AArgsR A α} {t s : MachineData} (v : β) (σ' : DS A.C) (g' : A.G)
    (hm : m y = .ok (v, σ')) (hr : sig.res v σ' s) (hg : A.Grows y.σ y.g σ' g') :
    (ACellsR A y.S y.B y.d σ' g' ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ⊢
      (amCR A sig m).post y t s :=
  fun hh hp => ⟨v, (σ', g'), pure_intro ⟨hm, hr, hg⟩ hh hp⟩

end ConLecheX86.F2.Compose.Bridge.CcvArmsA
