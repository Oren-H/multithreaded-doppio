import X86WP.Mech.Contract
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Prove.F9.LpsHas
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.F11.NestOccForms
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.F2.Prove.F11.NestOccGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

open_if_ns ConLecheX86.F2.Prove.F11

/-- The T14 kind of the walk (R0 `WM_OFF_NOCC` = 8 * C_WALK_BYTES). -/
abbrev noccKind : Nat := 8

/-- The ghosts of a call: the walk's (`WalkArgs`), the names list's address and cells, the holes' bounds. -/
structure NArgs where
  w : WalkArgs
  p : BitVec 64
  as : List (BitVec 32)
  flo : BitVec 64
  fhi : BitVec 64

/-- The memo-free value of the walk at `h`. -/
abbrev noccV (x : NArgs) (h : Nat) : Bool := noccP x.w.st (IbList.hs x.as) x.flo.toNat x.fhi.toNat h

/-- **What a live slot of kind 8 holds**: `1` exactly when a member or a hole occurs at the key's node. -/
def NoccSlot (x : NArgs) (key : BitVec 64) (res : BitVec 32) : Prop :=
  res = if noccV x key.toNat then 1#32 else 0#32

variable [XHost]

/-- **The contract of `ib_nest_occ_go`** for the handles below `n`. -/
def noccGoC (n : Nat) : Contract NArgs where
  pre x t := (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.ws) ∗ (x.p ↦₃₂ᵣ* x.as) ∗
    WalkCells t.regs.r14.toBitVec x.w.lim x.w.gen x.w.wbase x.w.mws ∗
    memRegion x.w.lo (t.regs.rsp.toBitVec.toNat - x.w.lo.toNat)
  args x t := x.w.st.WF2 ∧ ArenaOK2 x.w.st x.w.ws ∧ t.regs.rdi.toBitVec.toNat < n ∧
    t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ (x.w.st.viewE? t.regs.rdi.toBitVec.toNat).isSome ∧
    WalkOK (NoccSlot x) noccKind x.w ∧
    t.regs.rbx.toBitVec = x.p ∧ t.regs.rbp.toBitVec = BitVec.ofNat 64 x.as.length ∧ x.as.length < 2 ^ 60 ∧
    t.regs.r12.toBitVec = x.flo ∧ t.regs.r13.toBitVec = x.fhi
  post x t _ := ∃∗ mws' : List (BitVec 64),
    ⌜WalkAfter (NoccSlot x) noccKind x.w mws'⌝ ∗
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.ws) ∗ (x.p ↦₃₂ᵣ* x.as) ∗
      WalkCells t.regs.r14.toBitVec x.w.lim x.w.gen x.w.wbase mws' ∗
      memRegion x.w.lo (t.regs.rsp.toBitVec.toNat - x.w.lo.toNat))
  res x t s := s.regs.rax.toBitVec = if noccV x t.regs.rdi.toBitVec.toNat then 1#64 else 0#64
  ends _ t a s := GiveUpAt t a s
  acc x t := WalkAcc x.w t ∧ RdOK x.p (4 * x.as.length)

end ConLecheX86.F2.Prove.F11.NestOccGo

namespace ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

open ConLecheX86.F2.Prove.F11.NestOccGo

/-- The ghosts of a call of `ib_nest_occ`: the walk's (`WalkArgs`, the generation and the area at the entry), the
names list's address `nA` and its handles. -/
structure NestOccArgs where
  w : WalkArgs
  nA : BitVec 64
  names : List Handle

variable [XHost]

def nestOccK : Contract NestOccArgs where
  pre x t := (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.ws) ∗ HsRO x.nA x.names ∗
    WalkCells t.regs.r14.toBitVec x.w.lim x.w.gen x.w.wbase x.w.mws ∗
    memRegion x.w.lo (t.regs.rsp.toBitVec.toNat - x.w.lo.toNat)
  args x t := x.w.st.WF2 ∧ ArenaOK2 x.w.st x.w.ws ∧
    t.regs.rdi.toBitVec = x.nA ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.names.length ∧ x.names.length < 2 ^ 60 ∧
    (x.w.st.viewE? (t.regs.r8.toBitVec.setWidth 32).toNat).isSome ∧
    x.w.mws.length = aWords ∧ StampsLe x.w.gen x.w.mws ∧ x.w.lo.toNat + 48 ≤ x.w.lim.toNat ∧
    x.w.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat ∧ x.w.wbase.toNat + 8 * aWords ≤ 2 ^ 64
  post x t _ := ∃∗ gm : BitVec 32 × List (BitVec 64),
    ⌜WalkTopAfter noccKind x.w.gen x.w.mws gm.1 gm.2⌝ ∗
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.ws) ∗ HsRO x.nA x.names ∗
      WalkCells t.regs.r14.toBitVec x.w.lim gm.1 x.w.wbase gm.2 ∗
      memRegion x.w.lo (t.regs.rsp.toBitVec.toNat - x.w.lo.toNat))
  res x t s := s.regs.rax.toBitVec =
    if noccP x.w.st x.names t.regs.rdx.toBitVec.toNat t.regs.rcx.toBitVec.toNat
        (t.regs.r8.toBitVec.setWidth 32).toNat then 1#64 else 0#64
  ends _ t a s := GiveUpAt t a s
  acc x t := WalkAcc x.w t

end ConLecheX86.F2.Prove.F11
