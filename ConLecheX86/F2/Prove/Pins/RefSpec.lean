import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.Pins.Fresh
import X86WP.Loop.Tactic
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Pins.RefSpec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.F1 ConLecheX86.Prove.Pins
open_if_ns ConLecheX86.Model.Pins
open_if_ns ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.Pins
open ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Pins.Ref
open_if_ns ConLecheX86.Prove

structure Args where
  p : BitVec 64
  L : List (BitVec 8)
  i : Nat
  srt : Nat
  st : Store
  w : WholeImg2
  anonH : Handle
  lzH : Handle
  W : BitVec 64
  m : Scratch
  tab : Array HVal

variable [XHost]

def cells (x : Args) (B S : BitVec 64) (w : WholeImg2) : SepProp :=
  (x.p ↦ᵣ x.L) ∗ ((S + 840#64) ↦₆₄ x.W) ∗ ScratchCells x.W x.m ∗ WholeCells2 B S w

def pnRefC : Contract Args where
  pre x t := cells x t.regs.r15.toBitVec t.regs.r14.toBitVec x.w
  args x t := t.regs.rdi.toBitVec = x.p ∧ t.regs.rsi.toBitVec.toNat = x.i ∧ t.regs.rdx.toBitVec.toNat = x.srt ∧
    LineInv x.L ∧ ConLecheX86.F2.Prove.Pins.StoreOK x.st x.w x.anonH x.lzH ∧ ScratchOK x.m ∧ TmpOK x.m.tmp x.tab ∧ x.tab.size = x.i ∧
    x.W.toNat + 2 ^ 21 < 2 ^ 64
  post x t _ := ∃∗ w' : WholeImg2,
    ⌜ConLecheX86.F2.Prove.Pins.StoreOK x.st w' x.anonH x.lzH ∧ WGrow2 x.w w' ∧ WholeAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∧
      ConLecheX86.F2.Prove.Pins.WGeo x.w w'⌝ ∗
    cells x t.regs.r15.toBitVec t.regs.r14.toBitVec w'
  res x _ s := ∃ n r h, rdRef (line x.L) = some (r, (line x.L).drop n) ∧ n ≤ x.L.length ∧
    0x0A#8 ∉ x.L.take n ∧ ConLecheX86.Prove.Pins.Ref.getRef x.anonH x.lzH x.tab x.srt r = some h ∧
    s.regs.rax.toBitVec = BitVec.ofNat 64 h ∧ s.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 n
  ends _ t a s := GiveUpAt t a s
  acc x t := X86WP.RdOK x.p x.L.length ∧ X86WP.RdOK (t.regs.r14.toBitVec + 840#64) 8 ∧
    X86WP.RdOK (x.W + 32768#64) (8 * 131072) ∧ WholeAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.w

end ConLecheX86.F2.Prove.Pins.Ref
