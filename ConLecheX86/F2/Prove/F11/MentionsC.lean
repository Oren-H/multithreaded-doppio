import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.ViewK
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.Prove.F9.LpsHas
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.M4b.Shim
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.MentionsC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.MentionsGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.MentionsGo

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.Walk.Wn (NumSt)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Says)

variable [XHost]

def MentP (st : Store) (nm : List Handle) (e _ : Nat) (r : BitVec 32) : Prop := r.setWidth 64 = bw (mentP st nm e) + 1#64

abbrev MentQ (st : Store) (nm : List Handle) (N : Nat) : BitVec 64 → BitVec 32 → Prop := Says (2 ^ 32) 65535 N (MentP st nm)

/-- **The contract of `ib_mentions_any_go`** for the handles below `n`, the name list `as` at `p`. -/
def mentGoC (n : Nat) (p : BitVec 64) (as : List (BitVec 32)) : Contract KWalk where
  pre x t := (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ (p ↦₃₂ᵣ* as) ∗
    KWalkCells t.regs.r14.toBitVec x.lim x.c ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)
  args x t := x.st.WF2 ∧ ArenaOK2 x.st x.ws ∧ t.regs.rdi.toBitVec.toNat < n ∧ t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
    (x.st.viewE? t.regs.rdi.toBitVec.toNat).isSome ∧ KWalkOK (MentQ x.st (names as) x.c.num) x ∧
    t.regs.rbx.toBitVec = p ∧ t.regs.rbp.toBitVec = BitVec.ofNat 64 as.length ∧ as.length < 2 ^ 60
  post x t _ := ∃∗ c' : NumSt, ⌜KAfter (MentQ x.st (names as) x.c.num) x.c c'⌝ ∗
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ (p ↦₃₂ᵣ* as) ∗
      KWalkCells t.regs.r14.toBitVec x.lim c' ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))
  res x t s := s.regs.rax.toBitVec = bw (mentP x.st (names as) t.regs.rdi.toBitVec.toNat)
  ends _ t a s := GiveUpAt t a s
  acc x t := KWalkAcc x t ∧ RdOK p (4 * as.length)

structure MAArgs where
  w : KWalk
  as : List (BitVec 32)

/-- What a walk entry leaves of the area: whole, (WG) at the new generation, every kind but `k` live as before. -/
def EntryAfter (k : Nat) (x : WalkArgs) (gen' : BitVec 32) (mws' : List (BitVec 64)) : Prop :=
  mws'.length = aWords ∧ StampsLe gen' mws' ∧ ∀ j, j < 16 → j ≠ k → LiveFrom j x.gen x.mws gen' mws'

/-- What a walk entry asks of the area: whole, (WG), the guard's slack, the area inside the address space. -/
def EntryOK (x : WalkArgs) : Prop :=
  x.mws.length = aWords ∧ StampsLe x.gen x.mws ∧ x.lo.toNat + 48 ≤ x.lim.toNat ∧
    x.wbase.toNat + 8 * aWords ≤ 2 ^ 64

def mentAnyC : Contract MAArgs where
  pre y t := (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec y.w.ws) ∗ (t.regs.rdi.toBitVec ↦₃₂ᵣ* y.as) ∗
    KDoorCells t.regs.r14.toBitVec y.w.lim y.w.c ∗ memRegion y.w.lo (t.regs.rsp.toBitVec.toNat - y.w.lo.toNat)
  args y t := y.w.st.WF2 ∧ ArenaOK2 y.w.st y.w.ws ∧ t.regs.rdx.toBitVec.toNat < 2 ^ 32 ∧
    (y.w.st.viewE? t.regs.rdx.toBitVec.toNat).isSome ∧ KDoorOK y.w ∧
    t.regs.rsi.toBitVec = BitVec.ofNat 64 y.as.length ∧ y.as.length < 2 ^ 60 ∧
    y.w.lo.toNat + 80 ≤ t.regs.rsp.toBitVec.toNat
  post y t _ := ∃∗ c' : NumSt, ⌜KDoorAfter y.w.c c'⌝ ∗
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec y.w.ws) ∗ (t.regs.rdi.toBitVec ↦₃₂ᵣ* y.as) ∗
      KDoorCells t.regs.r14.toBitVec y.w.lim c' ∗ memRegion y.w.lo (t.regs.rsp.toBitVec.toNat - y.w.lo.toNat))
  res y t s := s.regs.rax.toBitVec = bw (mentP y.w.st (names y.as) t.regs.rdx.toBitVec.toNat)
  ends _ t a s := GiveUpAt t a s
  acc y t := KWalkAcc y.w t ∧ RdOK t.regs.rdi.toBitVec (4 * y.as.length)

end ConLecheX86.F2.Prove.F11.MentionsGo
