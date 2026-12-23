import ConLecheX86.Prove.F11.View
import ConLecheX86.Prove.F11.WalkPure

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.F11.DepthGo

open ConLecheX86.Prove.F11

/-- The T14 kind of the depth walk (R0 `WM_OFF_DEPTH` = 9 * C_WALK_BYTES). -/
abbrev depthKind : Nat := 9

/-- **What a live slot of kind 9 holds**: the memo-free depth of the key's node. -/
def DepthSlot (st : Store) (key : BitVec 64) (res : BitVec 32) : Prop := res.toNat = depthP st key.toNat

variable [XHost]

/-- **The contract of `ib_depth_go`** for the handles below `n`. -/
def depthGoC (n : Nat) : Contract WalkArgs where
  pre x t := (t.regs.r15.toBitVec ↦₆₄* x.ws) ∗ WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.mws ∗
    memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)
  args x t := x.st.WF ∧ ArenaOK x.st x.ws ∧ t.regs.rdi.toBitVec.toNat < n ∧ t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
    (x.st.viewE? t.regs.rdi.toBitVec.toNat).isSome ∧ WalkOK (DepthSlot x.st) depthKind x
  post x t _ := ∃∗ mws' : List (BitVec 64),
    ⌜WalkAfter (DepthSlot x.st) depthKind x mws'⌝ ∗
    ((t.regs.r15.toBitVec ↦₆₄* x.ws) ∗ WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase mws' ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))
  res x t s := s.regs.rax.toBitVec.toNat = depthP x.st t.regs.rdi.toBitVec.toNat
  ends _ t a s := GiveUpAt t a s
  acc x t := WalkAcc x t

end ConLecheX86.Prove.F11.DepthGo
