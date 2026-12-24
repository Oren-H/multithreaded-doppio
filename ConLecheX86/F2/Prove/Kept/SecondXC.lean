import ConLecheX86.F2.Prove.Kept.SecondX
import ConLecheX86.F2.Prove.Kept.KrFarDoors

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model.FormSets (Sets look)

namespace ConLecheX86.F2.Prove.Kept.SecondX

structure X2Args where
  t : X2Img
  m : Sets
  h : Nat

structure X2PutArgs where
  b : BitVec 64
  off : Bool
  m : Sets
  h : Nat
  v : Nat

structure KeptL (t s : MachineData) : Prop where
  rdx : s.regs.rdx = t.regs.rdx
  rsi : s.regs.rsi = t.regs.rsi
  rdi : s.regs.rdi = t.regs.rdi
  r9 : s.regs.r9 = t.regs.r9
  r10 : s.regs.r10 = t.regs.r10
  r11 : s.regs.r11 = t.regs.r11

structure KeptC (t s : MachineData) : Prop where
  rdx : s.regs.rdx = t.regs.rdx
  rsi : s.regs.rsi = t.regs.rsi
  rdi : s.regs.rdi = t.regs.rdi
  r9 : s.regs.r9 = t.regs.r9
  r11 : s.regs.r11 = t.regs.r11

variable [XHost]

def X2Acc (S : BitVec 64) (t : X2Img) : Prop := WrOK S 4096 ∧ WrOK t.base x2Bytes

def x2PutC : Contract X2PutArgs where
  pre x t := X2HeldIs t.regs.r14.toBitVec x.b x.off x.m
  args x t := t.regs.rdi.toBitVec.toNat = x.h ∧ 0 < x.h ∧ x.h < 2 ^ 32 ∧ t.regs.rdx.toBitVec.toNat % 2 ^ 32 = x.v ∧ 0 < x.v
  post x t _ := X2HeldIs t.regs.r14.toBitVec x.b x.off (takeIs x.off x.m x.h (BitVec.ofNat 32 x.v))
  res _ t s := KeptC t s
  acc x t := WrOK t.regs.r14.toBitVec 4096 ∧ WrOK x.b x2Bytes

def x2LookC : Contract X2Args where
  pre x t := X2Cells t.regs.r14.toBitVec x.t
  args x t := t.regs.rdi.toBitVec.toNat = x.h ∧ x.h < 2 ^ 32 ∧ X2Core x.t x.m
  post x t s := ⌜s.regs.rax.toBitVec.toNat = (look x.m x.h).getD 0 ∧ KeptL t s⌝ ∗ X2Cells t.regs.r14.toBitVec x.t
  acc x t := RdOK t.regs.r14.toBitVec 4096 ∧ RdOK x.t.base x2Bytes

structure X2Img.Fit (t : X2Img) : Prop where
  len : t.ws.length = 2 ^ x2Lg
  wrap : t.base.toNat + x2Bytes < 2 ^ 64

omit [XHost] in
theorem X2Core.fit {t : X2Img} {m : Sets} (h : X2Core t m) : t.Fit := ⟨h.len, h.wrap⟩

def x2ClearC : Contract X2Args where
  pre x t := X2Cells t.regs.r14.toBitVec x.t
  args x _ := x.t.Fit
  post x t _ := X2Held t.regs.r14.toBitVec x.t.base ∅
  res _ t s := KeptL t s ∧ s.regs.r8 = t.regs.r8
  acc x t := X2Acc t.regs.r14.toBitVec x.t

end ConLecheX86.F2.Prove.Kept.SecondX
