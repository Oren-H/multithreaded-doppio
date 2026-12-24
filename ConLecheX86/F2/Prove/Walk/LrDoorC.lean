import ConLecheX86.F2.Prove.Walk.LrC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

def LrArgs.at {V : Tables2} {Λ : LvSide} (x : LrArgs V Λ) (n : Nat) : LrArgs V Λ := { x with gen := BitVec.ofNat 32 n }

def LPostD {V : Tables2} {Λ : LvSide} (en : BitVec 32) (x : LrArgs V Λ) (f : Store → Option (Handle × Store)) (t s : MachineData) : SepProp :=
  ∃∗ c : LSt V Λ,
    ⌜(f x.st = some (s.regs.rax.toBitVec.toNat, c.st) ∧ Fix f c.st s.regs.rax.toBitVec.toNat ∧ (c.st.decodeE s.regs.rax.toBitVec.toNat).isSome ∧
      LOK (x.at c.ws.nst.num) t.regs.r15.toBitVec t.regs.r14.toBitVec c) ∧ Wn.NumRose en x.ws.nst c.ws.nst⌝ ∗
    lrCellsW x t.regs.r15.toBitVec t.regs.r14.toBitVec c

variable [XHost]

noncomputable def lrDC (V : Tables2) (Λ : LvSide) (en : BitVec 32) (dm dd : Nat) : Contract (LrArgs V Λ) :=
  { lrWC V Λ dm dd with
    pre := fun x t => lrCellsW x t.regs.r15.toBitVec t.regs.r14.toBitVec (LSt.init x) ∗ ((t.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rdi.toBitVec)
    args := fun x t => (lrWC V Λ dm dd).args x t ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat + 32 ∧ dm + 16 ≤ dd ∧ dm + 16 ≤ t.regs.rsp.toBitVec.toNat ∧ t.regs.rbp.toBitVec = 0#64 ∧
      t.regs.r12.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧ (∀ li, ∃ G : SepProp, Λ.cells t.regs.r15.toBitVec t.regs.r14.toBitVec li = (t.regs.r12.toBitVec ↦₆₄ t.regs.rbx.toBitVec) ∗ G) ∧
      Wn.NumGeom t.regs.r14.toBitVec
    post := fun x t s => LPostD en x (go Λ.ks Λ.us x.args x.vs.length x.k t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat) t s ∗ ((t.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rdi.toBitVec)
    acc := fun x t => (lrWC V Λ dm dd).acc x t ∧ RdOK (t.regs.rsp.toBitVec + 8#64) 8 ∧ RdOK (t.regs.rsp.toBitVec + 40#64) 8 }

end ConLecheX86.F2.Prove.Walk.Lr
