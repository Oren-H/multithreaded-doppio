import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.F2.Compose.Outer

open Kraken.X64

namespace ConLecheX86.F2.Compose.Values.OuterProdM

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer DG St GrowsW topW)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

variable [XHost] {L2 : Lim2}

/-- **The first component's layout ghost**: the whole image, the stack word and the fuel word are
shared, the outer part is the product's first half. -/
def dgFst {P Q : Outer L2} (g : DG (ConLecheX86.F2.Compose.OuterAll.prod P Q)) : DG P :=
  ⟨g.w, g.lim, g.phi, g.o.1⟩

/-- **The view at `prod P Q` is the view at `P` and the second component's cells.** -/
theorem vw_prod (P Q : Outer L2) (M : LMap) (S B : BitVec 64) (σ : St L2)
    (g : DG (ConLecheX86.F2.Compose.OuterAll.prod P Q)) :
    ConLecheX86.F2.Prove.F9.IfaceWholeM.VW (ConLecheX86.F2.Compose.OuterAll.prod P Q) M S B σ g =
      (ConLecheX86.F2.Prove.F9.IfaceWholeM.VW P M S B σ (dgFst g) ∗ Q.cells S B σ g.o.2) := by
  simp only [ConLecheX86.F2.Prove.F9.IfaceWholeM.VW, ConLecheX86.F2.Prove.F9.IfaceWholeM.VRW,
    ConLecheX86.F2.Prove.F9.IfaceWholeM.RestW, ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW,
    topW, dgFst, ConLecheX86.F2.Compose.OuterAll.prod]
  ac_rfl

theorem growsW_fst {P Q : Outer L2} {σ σ' : St L2} {g g' : DG (ConLecheX86.F2.Compose.OuterAll.prod P Q)}
    (h : GrowsW (ConLecheX86.F2.Compose.OuterAll.prod P Q) σ g σ' g') :
    GrowsW P σ (dgFst g) σ' (dgFst g') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, ho, hh, hf⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, ho.1, hh, hf⟩

/-- **`GrowsW` at a product, built from the first component's and the second's.** -/
theorem growsW_prod {P Q : Outer L2} {σ σ' : St L2} {g : DG (ConLecheX86.F2.Compose.OuterAll.prod P Q)}
    {w' : ConLecheX86.F2.Prove.View.WholeImg} {lim' : BitVec 64} {phi' : Nat} {o1' : P.O} {o2' : Q.O}
    (h : GrowsW P σ (dgFst g) σ' ⟨w', lim', phi', o1'⟩) (hq : Q.grows σ g.o.2 σ' o2') :
    GrowsW (ConLecheX86.F2.Compose.OuterAll.prod P Q) σ g σ' ⟨w', lim', phi', (o1', o2')⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, ho, hh, hf⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, ⟨ho, hq⟩, hh, hf⟩

/-- **A heap holding the view at a product holds the view at the first component.** -/
theorem vheld_fst {P Q : Outer L2} {M : LMap} {S B : BitVec 64} {σ : St L2}
    {g : DG (ConLecheX86.F2.Compose.OuterAll.prod P Q)}
    (h : ∃ hh, (ConLecheX86.F2.Prove.F9.IfaceWholeM.VW
      (ConLecheX86.F2.Compose.OuterAll.prod P Q) M S B σ g).holds hh) :
    ∃ hh, (ConLecheX86.F2.Prove.F9.IfaceWholeM.VW P M S B σ (dgFst g)).holds hh := by
  obtain ⟨hh, hhh⟩ := h
  rw [vw_prod] at hhh
  obtain ⟨h1, -, -, -, hP, -⟩ := hhh
  exact ⟨h1, hP⟩

end ConLecheX86.F2.Compose.Values.OuterProdM
