import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.ViewK
import ConLecheX86.F2.Prove.Walk.TwoWays

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F11 (WalkCells)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumCells)

namespace ConLecheX86.F2.Prove.F11

structure TWalk where
  w : KWalk
  gen : BitVec 32
  wbase : BitVec 64
  mws : List (BitVec 64)

def TWalk.old (x : TWalk) : WalkArgs := ⟨x.w.st, x.w.ws, x.w.lim, x.gen, x.wbase, x.mws, x.w.lo⟩

def T14Cells (S : BitVec 64) (gen : BitVec 32) (wbase : BitVec 64) (mws : List (BitVec 64)) : SepProp :=
  ((S + 532#64) ↦₃₂ gen) ∗ ((S + 928#64) ↦₆₄ wbase) ∗ (wbase ↦₆₄* mws)

def TWalkCells (S lim : BitVec 64) (c : NumSt) (gen : BitVec 32) (wbase : BitVec 64) (mws : List (BitVec 64)) : SepProp :=
  KDoorCells S lim c ∗ T14Cells S gen wbase mws

theorem tcells_old (S lim : BitVec 64) (c : NumSt) (gen : BitVec 32) (wbase : BitVec 64) (mws : List (BitVec 64)) :
    TWalkCells S lim c gen wbase mws = (WalkCells S lim gen wbase mws ∗ NumCells S c ∗ memRegion (S + 3920#64) 8) := by
  unfold TWalkCells KDoorCells KWalkCells T14Cells WalkCells
  ac_rfl

def TDoorOK (x : TWalk) : Prop := KDoorOK x.w ∧ x.mws.length = aWords ∧ StampsLe x.gen x.mws ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64

def TDoorAfter (x : TWalk) (c' : NumSt) (g' : BitVec 32) (m' : List (BitVec 64)) : Prop := KDoorAfter x.w.c c' ∧ m'.length = aWords ∧ StampsLe g' m'

def TWalkAcc [XHost] (x : TWalk) (t : MachineData) : Prop := KWalkAcc x.w t ∧ WrOK x.wbase (8 * aWords)

theorem TWalkAcc.old [XHost] {x : TWalk} {t : MachineData} (h : TWalkAcc x t) : WalkAcc x.old t := by
  obtain ⟨⟨h1, h2, -, h4⟩, h5⟩ := h
  exact ⟨h1, RdOK.of_wr (h2.sub 56 8 (by decide)), h2.sub 532 4 (by decide), RdOK.of_wr (h2.sub 928 8 (by decide)), h5, h4⟩

theorem mark_of_cells (S lim : BitVec 64) (c : NumSt) (gen : BitVec 32) (wbase : BitVec 64) (mws : List (BitVec 64)) :
    ∃ F : SepProp, TWalkCells S lim c gen wbase mws ⊢ ((S + 96#64) ↦₆₄ c.wk.mark) ∗ F := by
  unfold TWalkCells KDoorCells KWalkCells NumCells ConLecheX86.Hand.Kept.WkTab.WkCells ConLecheX86.Hand.Kept.WkTab.wkHints
  have r : ∀ {A P C F : SepProp}, P = (C ∗ F) → (A ∗ P) = (C ∗ (A ∗ F)) := fun h => by rw [h, sepConj_left_comm]
  have l : ∀ {A P C F : SepProp}, P = (C ∗ F) → (P ∗ A) = (C ∗ (F ∗ A)) := fun h => by rw [h, sepConj_assoc]
  exact ⟨_, Entails.of_eq (l (l (r (r (r (r (r (l (r (r rfl))))))))))⟩

end ConLecheX86.F2.Prove.F11
