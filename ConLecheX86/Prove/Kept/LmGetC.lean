import ConLecheX86.Prove.Kept.LmPutC
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Kept

namespace LImg

/-- One way's answer: the low half of its value word, if its key word is the whole key. (`o` is the way's
first word: `4 * set` for way 0, `4 * set + 2` for way 1.) -/
def wayRead (l : LImg) (o : Nat) (sid h : Nat) : Option Nat :=
  if l.word o = l.key sid h then some ((l.word (o + 1)).toNat % 2 ^ 32) else none

/-- **`lm_get`'s answer**: way 0, else way 1, of the key's set; `0` = no entry. (A zero way answers only for a
zero key, and its value word is then `0` too, so the answer is `0` either way.) -/
def get (l : LImg) (sid h : Nat) : Nat :=
  match l.wayRead (4 * l.set sid h) sid h with
  | some v => v
  | none => match l.wayRead (4 * l.set sid h + 2) sid h with
    | some v => v
    | none => 0

end LImg

namespace LmGet

/-- The ghost values of a call: the image (with the generation the call reads), the handle, the memo. The
fields are `LmPut.Args`', so a caller that holds one holds the other. -/
structure Args where
  l : LImg
  h : Nat
  sid : Nat

variable [XHost]

def lmGetC : Contract Args where
  pre x t := LCells t.regs.r14.toBitVec x.l ∗
    ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)
  args x t := LOK x.l ∧ t.regs.rdi.toBitVec.toNat % 2 ^ 32 = x.h ∧
    t.regs.r9.toBitVec.toNat % 2 ^ 32 = x.sid ∧ x.sid < 8
  post x t s := ⌜s.regs.rax.toBitVec.toNat = x.l.get x.sid x.h⌝ ∗
    (LCells t.regs.r14.toBitVec x.l ∗
      ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen))
  acc x t := RdOK t.regs.r14.toBitVec 4096 ∧ RdOK x.l.base (8 * x.l.ws.length)

theorem lmGetC_pre (x : Args) (t : MachineData) :
    lmGetC.pre x t = (LCells t.regs.r14.toBitVec x.l ∗
      ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)) := rfl

theorem lmGetC_post (x : Args) (t s : MachineData) :
    lmGetC.post x t s = (⌜s.regs.rax.toBitVec.toNat = x.l.get x.sid x.h⌝ ∗
      (LCells t.regs.r14.toBitVec x.l ∗
        ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen))) := rfl

end LmGet

end ConLecheX86.Prove.Kept
