import X86WP.Loop.Tactic
import ConLecheX86.Prove.Kept.Direct
import ConLecheX86.Prove.Kept.LeqvGet
import ConLecheX86.Prove.Kept.RuleGet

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

def ruleNew (x : PArgs) : DImg :=
  if (x.au.getD (x.c + 4) 0#32).toNat = 0 then x.tab
  else x.tab.put (x.tab.slotOf (ruleHash x.c x.cj x.us)) (keyW x.c x.us) (BitVec.ofNat 64 (x.cj + x.body * 2 ^ 32))

variable [XHost]

def rulePutC : Contract PArgs where
  pre x t := DCells t.regs.r14.toBitVec 904#64 608#64 616#64 x.tab ∗ X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.au
  args x t := t.regs.rdi.toBitVec.toNat = x.c ∧ t.regs.rsi.toBitVec.toNat = x.cj ∧
    t.regs.rdx.toBitVec.toNat = x.us ∧ t.regs.rcx.toBitVec.toNat = x.body ∧ x.c < 2 ^ 32 ∧ x.cj < 2 ^ 32 ∧
    x.us < 2 ^ 32 ∧ x.body < 2 ^ 32 ∧ DOK x.tab ∧ x.c + 4 < x.au.length ∧ x.au.length ≤ 2 ^ 32
  post x t _ := DCells t.regs.r14.toBitVec 904#64 608#64 616#64 (ruleNew x) ∗
    X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.au
  acc x t := RdOK t.regs.r14.toBitVec 4096 ∧ WrOK x.tab.base (16 * x.tab.cap) ∧
    RdOK t.regs.r15.toBitVec (4 * x.au.length)

theorem rulePutC_pre (x : PArgs) (t : MachineData) :
    rulePutC.pre x t.noMem =
      (DCells t.regs.r14.toBitVec 904#64 608#64 616#64 x.tab ∗ X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.au) :=
  rfl

end ConLecheX86.F2.Prove.Kept
