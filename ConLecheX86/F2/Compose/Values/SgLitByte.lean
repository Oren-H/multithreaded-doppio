import ConLecheX86.F2.Prove.F9.ArmsWholeStatedM
import ConLecheX86.F2.Prove.F9.Sg.DeclGateLaws
import ConLecheX86.Hand.F2.Compose.Values.ArmsGeoR

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer DG St fvW IfaceWholeLawsR)
open ConLecheX86.F2.Prove.F9.Arms (ArmsIR stOR)
open ConLecheX86.F2.Prove.F9.PinsC (VHeldR)
open ConLecheX86.F2.Prove.F9.Sg (LitByteLaw)

namespace ConLecheX86.F2.Compose.Values.SgLitByte

variable [XHost]

omit [XHost] in
/-- A cell of the kept cells taken out of the view. -/
theorem out_kept (t s u e h x p l c r w : SepProp) :
    (t ∗ (s ∗ u ∗ e ∗ h ∗ (x ∗ p ∗ l ∗ c ∗ r) ∗ w)) = (c ∗ (t ∗ s ∗ u ∗ e ∗ h ∗ x ∗ p ∗ l ∗ r ∗ w)) := by
  ac_rfl

/-- The pure part of the whole view over the map, read off a heap that holds the view. -/
theorem pureW_held (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (O : Outer L2) {S B : BitVec 64}
    {σ : St L2} {g : DG O} (hv : ∃ h, (ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g).holds h) :
    ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g := by
  obtain ⟨h, hh⟩ := hv
  have he : ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g =
      (⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g⌝ ∗
        (ConLecheX86.F2.Prove.View.WholeM.WholeCells M S B g.w ∗
          ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗ O.cells S B σ g.o)) := by
    rw [ConLecheX86.F2.Prove.F9.IfaceWholeM.v_whole]
    simp only [ConLecheX86.F2.Prove.F9.IfaceWholeM.RestW]
    ac_rfl
  rw [he, pure_sepConj] at hh
  exact hh.1

/-- **The literal word of the whole view over the map**: a cell of the view, and what its bits say of the table. -/
theorem litWord_whole (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader}
    {room : Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) (S B : BitVec 64)
    (σ : St L2) (g : DG O)
    (hH : VHeldR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) S B σ g) :
    ∃ F : SepProp, (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).V S B σ g =
        (((S + 704#64) ↦₆₄ g.w.kept.lr) ∗ F) ∧
      ConLecheX86.Prove.View.LitBasisWk σ.rs.store (fvW σ) g.w.kept.lr :=
  ⟨_, out_kept _ _ _ _ _ _ _ _ _ _ _, (pureW_held M O hH).1.2.2.2.2.2.lit.1⟩

end ConLecheX86.F2.Compose.Values.SgLitByte
