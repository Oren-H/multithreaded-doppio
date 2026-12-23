import ConLecheX86.FlushCone.Cap16.PromoteBvarCM
import ConLecheX86.Compose.Bridge.CcvArmsA
import ConLecheX86.Prove.F0.LayoutFactsM
import ConLecheX86.F2.FlushCone.Cap16.PromoteBvarCM
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open ConLecheX86.Model X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.View (wT)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St fvW Outer DG IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.Prove.F9.IfaceWhole (sat_pure_ofW)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.Cap16.BvarSweep (BvarView)
open ConLecheX86.Prove.F9.Flush (LArgs)

namespace ConLecheX86.F2.Prove.Cap16.PartBvarAcc

open ConLecheX86.F2.Prove.Cap16.PartStep (ICM)
open ConLecheX86.F2.Prove.Cap16.BvarCM (bvarViewCM)

section

variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : IfaceWholeLawsR L2 rd room cap preB)

/-- **The view's whole pure part read off a memory that holds the view**: the proof of
`IfaceWholeM.inv_ofW`, stopping at `sat_pure_ofW`. -/
theorem pureW_of_satM (O : Outer L2) {S B : BitVec 64} {σ : St L2} {g : DG O} {m : Mem 64} {F : SepProp}
    (h : m ⊨ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g ∗ F) :
    ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g := by
  have e : (ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g ∗ F) =
      ((⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g⌝ ∗
        (ConLecheX86.F2.Prove.View.WholeM.WholeCells M S B g.w ∗
          ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗ O.cells S B σ g.o)) ∗ F) := by
    rw [ConLecheX86.F2.Prove.F9.IfaceWholeM.v_whole]
    simp only [ConLecheX86.F2.Prove.F9.IfaceWholeM.RestW]
    ac_rfl
  rw [e] at h
  exact sat_pure_ofW h

/-- **The table's writability from the view's pure part**. -/
theorem bvarAcc_of_pureW (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw))
    (hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Lw) M S B s g)
    (hacc : ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B) :
    ConLecheX86.Prove.Store.BvarAcc g.w.tv.bv := by
  have h : ConLecheX86.Prove.Store.BvarAcc g.w.tv.bv ∧
      ConLecheX86.Prove.Store.GenAcc g.w.tv.gen := (hP.2.1 hacc).2.1
  exact h.1

/-- **`capBvarSweep_meets_code`'s `hwr` at this instance**. -/
theorem hwr_CM (x : LArgs (ICM M F11 Front Lw L)) (m : Mem 64) (Fr : SepProp)
    (hm : m ⊨ (ICM M F11 Front Lw L).V x.S x.B x.s x.g ∗ Fr)
    (hacc : (ICM M F11 Front Lw L).Acc x.S x.B) :
    ConLecheX86.Prove.Store.BvarAcc ((bvarViewCM M F11 Front Lw L).bv x.S x.B x.s x.g) :=
  bvarAcc_of_pureW M F11 Front Lw x.S x.B x.s x.g (pureW_of_satM M (theOuterCM F11 Front M Lw) hm) hacc

end

end ConLecheX86.F2.Prove.Cap16.PartBvarAcc
