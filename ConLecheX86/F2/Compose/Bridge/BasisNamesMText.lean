import ConLecheX86.F2.Compose.Bridge.BasisNamesM
import ConLecheX86.F2.Prove.F9.BasisNamesOkText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model
open_if_ns ConLecheX86.F2.Model
open ConLecheX86.Prove.Store (StoreCells2 StoreImg2 StoreImgOK2 StoreAcc2)
open ConLecheX86.F2.Prove.F9.IfaceWhole (CW St St.rs fvW Outer DG topW RecLiveW IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.Prove.F9.IfaceWhole (EnvCellsR)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd)
open ConLecheX86.Prove.F9.Pin (PinsOK)

namespace ConLecheX86.F2.Compose.Bridge.BasisM

open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge
open ConLecheX86.Prove.F9.Decl (KArgs basisC StackCells)

theorem basisC_at_textM [XHost] {L2 : Lim2} (O : Outer L2) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    {rd : Parse.LineReader} {room : Parse.Room}
    {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.basis_names_ok k)
    (hP : (ConLecheX86.Prove.F9.Exh.exh ConLecheX86.F2.Prove.F9.PinList.pinListC).Meets 0
      (Kraken.Labels.label! "pin_list_ok"))
    (hpins : ∀ (σ : St L2) (g : DG O),
      F2.Prove.View.WholeM.WholeRep M L2 (fvW σ) g.w σ.rs → PinsOK σ.rs.store g.w.hs)
    (hdecD : ∀ (σ : St L2) (r : DeclH), RecLiveW σ r → (σ.rs.store.decD r).isSome) :
    (basisC (F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L)).Meets 0
      (Kraken.Labels.label! "basis_names_ok") :=
  basisC_of_basisNamesC_M O M L (ConLecheX86.F2.Prove.F9.BasisNames.basis_names_ok_meets hk hP) hpins hdecD

end ConLecheX86.F2.Compose.Bridge.BasisM
