import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkCells
import ConLecheX86.F2.Prove.Walk.BwClear
import ConLecheX86.F2.Prove.Walk.KeyRule
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumGeom oWn wnWords wnSlots Place IsPlace NumAcc)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Memo KeyOf putK)

namespace ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

structure KWalk where
  st : Store
  ws : List (BitVec 32)
  lim : BitVec 64
  c : NumSt
  lo : BitVec 64

def KWalkOK (Q : BitVec 64 → BitVec 32 → Prop) (x : KWalk) : Prop := Memo Q x.c.num x.c ∧ x.lo.toNat + 48 ≤ x.lim.toNat

structure KAfter (Q : BitVec 64 → BitVec 32 → Prop) (c c' : NumSt) : Prop where
  memo : Memo Q c.num c'
  old : c'.old = c.old
  mark : c'.wk.mark = c.wk.mark

variable {Q : BitVec 64 → BitVec 32 → Prop}

theorem KAfter.refl {c : NumSt} (h : Memo Q c.num c) : KAfter Q c c := ⟨h, rfl, rfl⟩

theorem KAfter.trans {a b c : NumSt} (h1 : KAfter Q a b) (h2 : KAfter Q b c) : KAfter Q a c :=
  ⟨h1.memo.num ▸ h2.memo, h2.old.trans h1.old, h2.mark.trans h1.mark⟩

theorem KAfter.ok {x : KWalk} (hx : KWalkOK Q x) {c' : NumSt} (h : KAfter Q x.c c') : KWalkOK Q { x with c := c' } :=
  ⟨by show Memo Q c'.num c'; rw [h.memo.num]; exact h.memo, hx.2⟩

theorem KAfter.put {c c' : NumSt} (h : KAfter Q c c') {i : Place} (hi : IsPlace i) {k : BitVec 64} (hk : KeyOf c.num k) {r : BitVec 32} (hs : Q k r) : KAfter Q c (putK c' i k r) :=
  ⟨h.memo.put hi hk hs, (Walk.Wn.Key.putK_old ..).trans h.old, (Walk.Wn.Key.putK_mark ..).trans h.mark⟩

def KDoorCells (S lim : BitVec 64) (c : NumSt) : SepProp := KWalkCells S lim c ∗ memRegion (S + 3920#64) 8

def KDoorOK (x : KWalk) : Prop := NumOK x.c ∧ x.lo.toNat + 48 ≤ x.lim.toNat

def KDoorAfter (_c c' : NumSt) : Prop := NumOK c'

def KWalkAcc [XHost] (x : KWalk) (t : MachineData) : Prop :=
  RdOK t.regs.r15.toBitVec (4 * x.ws.length) ∧ WrOK t.regs.r14.toBitVec 4096 ∧ NumAcc t.regs.r14.toBitVec ∧ StackArea x.lo t.regs.rsp.toBitVec

end ConLecheX86.F2.Prove.F11
