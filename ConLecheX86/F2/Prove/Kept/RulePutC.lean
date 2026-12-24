import X86WP.Loop.Tactic
import ConLecheX86.Prove.Kept.Direct
import ConLecheX86.Prove.Kept.LeqvGet
import ConLecheX86.Prove.Kept.RuleGet
import ConLecheX86.F2.Prove.Kept.RuleSpareImg
import ConLecheX86.F2.Prove.Kept.SecondImg

open Kraken.X64

open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt RdOK WrOK)
open ConLecheX86.Prove.Kept (DImg DCells DOK keyW ruleHash)

namespace ConLecheX86.F2.Prove.Kept

structure PArgs where
  tab : DImg
  au : List (BitVec 32)
  c : Nat
  cj : Nat
  us : Nat
  body : Nat
  xw : BitVec 32 × BitVec 32

def driveOut (t : DImg) (i : Nat) (k : BitVec 64) (cj : Nat) : Option DImg :=
  if t.w0 i = 0#64 ∨ (t.w0 i = k ∧ (t.w1 i).toNat % 2 ^ 32 = cj) then some t.spares
  else Spare.spKeep t.spares (t.w0 i) (t.w1 i) 16 (ConLecheX86.Model.RuleSpare.start i)

def putSlot (t : DImg) (i : Nat) (k v : BitVec 64) (cj : Nat) : DImg := (t.put i k v).setSpare ((driveOut t i k cj).getD t.spares).ws

def asleepW : BitVec 32 × BitVec 32 := (BitVec.ofNat 32 SecondX.x2Top, 0#32)

def ruleNew (x : PArgs) : DImg :=
  if (x.au.getD (x.c + 4) 0#32).toNat = 0 then x.tab
  else putSlot x.tab (x.tab.slotOf (ruleHash x.c x.cj x.us)) (keyW x.c x.us) (BitVec.ofNat 64 (x.cj + x.body * 2 ^ 32)) x.cj

def wordsNew (x : PArgs) : BitVec 32 × BitVec 32 :=
  if (x.au.getD (x.c + 4) 0#32).toNat = 0 then x.xw
  else if (driveOut x.tab (x.tab.slotOf (ruleHash x.c x.cj x.us)) (keyW x.c x.us) x.cj).isSome then x.xw else asleepW

/-- Their cells. -/
def XwCells (S : BitVec 64) (w : BitVec 32 × BitVec 32) : SepProp := ((S + 3876#64) ↦₃₂ w.1) ∗ ((S + 3892#64) ↦₃₂ w.2)

variable [XHost]

def rulePutC : Contract PArgs where
  pre x t := DCells t.regs.r14.toBitVec 904#64 608#64 616#64 x.tab ∗ X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.au ∗ XwCells t.regs.r14.toBitVec x.xw
  args x t := t.regs.rdi.toBitVec.toNat = x.c ∧ t.regs.rsi.toBitVec.toNat = x.cj ∧
    t.regs.rdx.toBitVec.toNat = x.us ∧ t.regs.rcx.toBitVec.toNat = x.body ∧ x.c < 2 ^ 32 ∧ x.cj < 2 ^ 32 ∧
    x.us < 2 ^ 32 ∧ x.body < 2 ^ 32 ∧ DOK x.tab ∧ x.c + 4 < x.au.length ∧ x.au.length ≤ 2 ^ 32 ∧ x.tab.spare.length = 65536
  post x t _ := DCells t.regs.r14.toBitVec 904#64 608#64 616#64 (ruleNew x) ∗
    X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.au ∗ XwCells t.regs.r14.toBitVec (wordsNew x)
  acc x t := WrOK t.regs.r14.toBitVec 4096 ∧ WrOK x.tab.base (16 * x.tab.cap) ∧
    RdOK t.regs.r15.toBitVec (4 * x.au.length) ∧ WrOK (t.regs.r14.toBitVec + 56098816#64) 524288

end ConLecheX86.F2.Prove.Kept
