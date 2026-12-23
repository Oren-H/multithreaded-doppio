import ConLecheX86.F2.Prove.F1.PsLines3View
import ConLecheX86.F2.Prove.F1.Rn.ParseC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.Twin (frParseCT)
open ConLecheX86.F2.Prove.F1.Rn (rnFrontCT zeroTabs)
open ConLecheX86.Prove.F1.Rn (TabCells)

namespace ConLecheX86.F2.Prove.F1.PsLines2

variable [XHost]

attribute [local irreducible] RdMem

/-- **`c` with the reader's own memory lent.** -/
def withRd {α : Type} (c : Contract α) : Contract α where
  pre x t := c.pre x t ∗ RdMem t.regs.r14.toBitVec
  args x t := c.args x t
  post x t s := c.post x t s ∗ RdMem t.regs.r14.toBitVec
  res x t s := c.res x t s
  ends x t a s := c.ends x t a s
  acc x t := c.acc x t ∧ RdMemAcc t.regs.r14.toBitVec

/-- A function that does not touch that memory. -/
theorem meets_withRd {α : Type} {c : Contract α} {d : Nat} {e : Int64} (h : c.Meets d e) : (withRd c).Meets d e := by
  refine Contract.Meets.refine h ?_
  intro y t _ _ ha hac _
  exact ⟨y, RdMem t.noMem.regs.r14.toBitVec, entails_refl _, ha, hac.1, fun _ => entails_refl _, fun _ hr => hr, fun _ _ he => he⟩

/-- **`fr_parse` over the larger view lends that memory.** -/
theorem frParse_withRd {V : Tables2} {W : RestView} {room : Room} {d : Nat} {e : Int64} (h : (frParseCT V (withTab (withLoop W)) room).Meets d e) :
    (withRd (frParseCT V W room)).Meets d e := by
  refine Contract.Meets.refine h ?_
  intro y t m R hargs hacc _
  obtain ⟨h1, h2, h3, h4⟩ := hargs
  obtain ⟨⟨g1, g2, g3, g4, g5, g6, ⟨k1, k2, k3, k4⟩⟩, hrd⟩ := hacc
  refine ⟨⟨y.p, ofW (onLoop y.q), y.base, y.B, y.tb, y.pb, y.hpb⟩, emp, ?_, ⟨h1, h2, h3, h4⟩, ⟨g1, g2, g3, g4, g5, g6, ⟨k1, k2, k3, ⟨k4, hrd.2⟩, hrd.1⟩⟩, ?_,
    fun s hs => hs, fun a s hs => hs⟩
  · rw [sepConj_emp]
    simp only [withRd, frParseCT, PCells_withMem, sepConj_assoc]
    exact entails_refl _
  · intro s
    rw [sepConj_emp]
    simp only [withRd, frParseCT, sepExists_sepConj, sepConj_assoc, PCells_withMem]
    refine sepExists_elim fun p' => sepExists_elim fun q' => ?_
    refine pure_elim fun hp => ?_
    obtain ⟨p1, p2, ⟨m1, m2, m3, m4⟩, p4, p5, p6⟩ := hp
    refine entails_trans ?_ (sepExists_intro p')
    refine entails_trans ?_ (sepExists_intro (unLoop (toW q')))
    exact pure_intro ⟨p1, p2, ⟨m1, m2, m3, m4.1.1⟩, p4, p5, p6⟩

/-- **`fr_parse` meets the contract of the input's parse**, with that memory lent. -/
theorem frParse_withRd_rnFront {V : Tables2} {W : RestView} {room : Room} {d : Nat} {e : Int64} (h : (withRd (frParseCT V W room)).Meets d e) :
    (withRd (rnFrontCT V W room)).Meets d e := by
  refine Contract.Meets.refine h (fun x t m R hargs hacc _ => ?_)
  refine ⟨x, TabCells t.noMem.regs.r14.toBitVec zeroTabs, ?_, hargs.1, ⟨hacc.1.1, hacc.2⟩, fun s => ?_, fun _ h => h, fun _ _ h => h⟩
  · show ((frParseCT V W room).pre x t.noMem ∗ TabCells _ zeroTabs) ∗ RdMem _ ⊢ ((frParseCT V W room).pre x t.noMem ∗ RdMem _) ∗ TabCells _ zeroTabs
    exact Entails.of_eq (by ac_rfl)
  · refine entails_trans (Entails.of_eq (?_ : _ = ((frParseCT V W room).post x t.noMem s ∗ TabCells t.noMem.regs.r14.toBitVec zeroTabs) ∗
      RdMem t.noMem.regs.r14.toBitVec)) (sepConj_mono_left ?_)
    · show ((frParseCT V W room).post x t.noMem s ∗ RdMem _) ∗ TabCells _ zeroTabs = _
      ac_rfl
    · simp only [rnFrontCT, frParseCT]
      rw [sepExists_sepConj]
      refine sepExists_elim fun p' => ?_
      rw [sepExists_sepConj]
      refine sepExists_elim fun q' => ?_
      rw [sepConj_assoc]
      refine SepProp.pure_elim fun hφ => ?_
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hφ
      obtain ⟨m', h7, -⟩ := ConLecheX86.F2.Prove.F1.RenumLines.streamR_of_streamM hargs.2 h1
      exact Entails.sepExists_right p' (Entails.sepExists_right q' (Entails.sepExists_right m'
        (Entails.sepExists_right zeroTabs (SepProp.pure_intro ⟨h7, h2, h3, h4, h5, h6⟩))))

end ConLecheX86.F2.Prove.F1.PsLines2
