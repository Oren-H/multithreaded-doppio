import ConLecheX86.F2.Prove.F1.PsLines3View
import ConLecheX86.F2.Prove.F1.Gap.FarMem

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.F1.Gap (frParseF pgLineG PCellsG PCellsS)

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

/-- **`fr_parse` over the larger view lends that memory.** -/
theorem frParse_withRd {V : Tables2} {W : RestView} {room : Room} {d : Nat} {e : Int64} (h : (frParseF V (withMem W) room).Meets d e) :
    (withRd (frParseF V W room)).Meets d e := by
  refine Contract.Meets.refine h ?_
  intro y t m R hargs hacc _
  obtain ⟨h1, h2, h3, h4⟩ := hargs
  obtain ⟨⟨g1, g2, g3, g4, g5, g6, ⟨k1, k2, k3, k4⟩, gf⟩, hrd⟩ := hacc
  refine ⟨⟨⟨y.a.p, onMem y.a.q, y.a.base, y.a.B, y.a.tb, y.a.pb, y.a.hpb⟩, y.m, y.sm⟩, emp, ?_, ⟨h1, h2, h3, h4⟩, ⟨g1, g2, g3, g4, g5, g6, ⟨k1, k2, k3, k4, hrd⟩, gf⟩, ?_,
    fun s hs => hs, fun a s hs => hs⟩
  · rw [sepConj_emp]
    simp only [withRd, frParseF, PCellsS, PCells_withMem, sepConj_assoc]
    exact Entails.of_eq (by ac_rfl)
  · intro s
    rw [sepConj_emp]
    simp only [withRd, frParseF, PCellsS, sepExists_sepConj, sepConj_assoc, PCells_withMem]
    refine sepExists_elim fun p' => sepExists_elim fun m' => sepExists_elim fun q' => sepExists_elim fun b' => ?_
    refine pure_elim fun hp => ?_
    obtain ⟨p1, p2, ⟨m1, m2, m3, m4⟩, p4, p5, p6⟩ := hp
    refine entails_trans ?_ (sepExists_intro p')
    refine entails_trans ?_ (sepExists_intro m')
    refine entails_trans ?_ (sepExists_intro (unMem q'))
    refine entails_trans ?_ (sepExists_intro b')
    refine entails_trans (Entails.of_eq ?_) (pure_intro ⟨p1, p2, ⟨m1, m2, m3, m4.1⟩, p4, p5, p6⟩)
    ac_rfl

/-- **`pg_line` over the view with the reader's own memory.** -/
theorem pgLineG_lend {V : Tables2} {W : RestView} {room : Room} {d : Nat} {e : Int64} (h : (pgLineG V W room).Meets d e) :
    (pgLineG V (withMem W) room).Meets d e := by
  refine Contract.Meets.refine h ?_
  intro y t m R hargs hacc _
  obtain ⟨h1, h2, h3, h4⟩ := hargs
  obtain ⟨g1, ⟨k1, k2, k3, k4, k5⟩, gf⟩ := hacc
  refine ⟨⟨y.p, y.k, unMem y.q, y.base, y.L, y.first⟩, RdMem t.noMem.regs.r14.toBitVec, ?_, ⟨h1, h2, h3, h4⟩, ⟨g1, ⟨k1, k2, k3, k4⟩, gf⟩, ?_,
    fun s hs => hs, fun a s hs => hs⟩
  · show (y.base ↦ᵣ y.L) ∗ W.ro ∗ PCellsG V (withMem W) _ _ y.q y.k ⊢ ((y.base ↦ᵣ y.L) ∗ W.ro ∗ PCellsG V W _ _ (unMem y.q) y.k) ∗ RdMem _
    simp only [PCellsG, PCells_withMem, sepConj_assoc]
    exact Entails.of_eq (by ac_rfl)
  · intro s
    simp only [pgLineG, sepExists_sepConj, sepConj_assoc]
    refine sepExists_elim fun p' => sepExists_elim fun k' => sepExists_elim fun q' => ?_
    refine pure_elim fun hp => ?_
    obtain ⟨p1, p2, ⟨⟨m1, m2, m3, m4⟩, mf⟩, p4, p5, p6⟩ := hp
    refine entails_trans ?_ (sepExists_intro p')
    refine entails_trans ?_ (sepExists_intro k')
    refine entails_trans ?_ (sepExists_intro (onMem q'))
    refine entails_trans (Entails.of_eq ?_) (pure_intro ⟨p1, p2, ⟨⟨m1, m2, m3, m4, k5⟩, mf⟩, p4, p5, p6⟩)
    show _ = (y.base ↦ᵣ y.L) ∗ W.ro ∗ PCellsG V (withMem W) _ _ (onMem q') k'
    simp only [PCellsG, PCells_withMem]
    show _ = (y.base ↦ᵣ y.L) ∗ W.ro ∗ (PCells V W _ _ q' ∗ RdMem _) ∗ _
    ac_rfl

end ConLecheX86.F2.Prove.F1.PsLines2
