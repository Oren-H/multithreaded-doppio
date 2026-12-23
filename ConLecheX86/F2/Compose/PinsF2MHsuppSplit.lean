import ConLecheX86.F2.Compose.PinsF2MAreas
import ConLecheX86.F2.Prove.F9.IfaceWholeM

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.F2.Walk.Support (Supp supp_sepConj supp_pure)

namespace ConLecheX86.F2.Compose.PinsM.HsuppSplit

/-- **DECL/BLOCK, the view and ORDER**. -/
theorem supp_cells_order {Q : BitVec 64 → HeapCell → Prop} (I : ConLecheX86.Prove.F9.Decl.Iface)
    {S B ob : BitVec 64} {d : ConLecheX86.Prove.F1.Decl.DeclImg} {σ : I.P.St} {g : I.G} {os : List (BitVec 32)}
    (hD : Supp Q (ConLecheX86.Prove.F1.Decl.DeclCells S d)) (hV : Supp Q (I.V S B σ g))
    (hO : Supp Q (ConLecheX86.Prove.F9.Decl.OrderCells S ob os)) :
    Supp Q (ConLecheX86.Prove.F9.Decl.Cells I S B d σ g ∗ ConLecheX86.Prove.F9.Decl.OrderCells S ob os) :=
  supp_sepConj (supp_sepConj hD hV) hO

theorem supp_VW [XHost] {Q : BitVec 64 → HeapCell → Prop} {L2 : ConLecheX86.Model.Lim2}
    {O : ConLecheX86.F2.Prove.F9.IfaceWhole.Outer L2} {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap}
    {S B : BitVec 64} {σ : ConLecheX86.F2.Prove.F9.IfaceWhole.St L2} {g : ConLecheX86.F2.Prove.F9.IfaceWhole.DG O}
    (h1 : Supp Q ((S + 1256#64) ↦₆₄ ConLecheX86.F2.Prove.F9.IfaceWhole.topW O S B g))
    (h2 : Supp Q (ConLecheX86.Prove.Store.StoreCells2 B S g.w.img))
    (h3 : Supp Q (ConLecheX86.F2.Prove.View.wT.cells S g.w.tv))
    (h4 : Supp Q (ConLecheX86.Prove.F9.IfaceWhole.EnvCellsR S g.w.env))
    (h5 : Supp Q (ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs))
    (h6 : Supp Q (ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B g.w.kept))
    (h7 : Supp Q (ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false))
    (h8 : Supp Q (O.cells S B σ g.o)) :
    Supp Q (ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g) := by
  unfold ConLecheX86.F2.Prove.F9.IfaceWholeM.VW ConLecheX86.F2.Prove.F9.IfaceWholeM.VRW
    ConLecheX86.F2.Prove.F9.IfaceWholeM.RestW
  exact supp_sepConj h1 (supp_sepConj h2 (supp_sepConj h3 (supp_sepConj h4 (supp_sepConj h5
    (supp_sepConj h6 (supp_sepConj h7 (supp_sepConj h8 (supp_pure _))))))))

end ConLecheX86.F2.Compose.PinsM.HsuppSplit
