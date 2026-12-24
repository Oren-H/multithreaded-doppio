import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Prove.F10.PrepCodeC16
import ConLecheX86.Prove.F10.PrepWords
import ConLecheX86.F2.Prove.F10.PrepPure
import ConLecheX86.Prove.Store.WordsSub
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.F2.Prove.F10.Prep ConLecheX86.F2.Prove.F10.PrepPure
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)
open ConLecheX86.Prove.F1 (GiveUpAt)

namespace ConLecheX86.F2.Prove.F10.PrepareC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.PrepareC16

/-! ## The model's values of a call -/

/-- The picks (M5's `picksH` on the prelude keys and the input records). -/
abbrev picks {H : HoistSpec} (x : Args H) : List (Option Nat) := picksH x.keys x.ds.toList

/-- The picked input indices. -/
abbrev sel {H : HoistSpec} (x : Args H) : List Nat := (picks x).filterMap id

/-- Pass B's cells after `q` input records: the non-picked indices `5 + i`, `i < q`. -/
def restC {H : HoistSpec} (x : Args H) (q : Nat) : List (BitVec 32) := (restIdx (sel x) q).map (BitVec.ofNat 32)

def cellsB {H : HoistSpec} (x : Args H) (cs : List (BitVec 32)) (q : Nat) : List (BitVec 32) :=
  cs.take 5 ++ restC x q ++ cs.drop (5 + (restIdx (sel x) q).length)

/-- The count of ORDER's sequence: the five front slots and the rest. -/
def mOf {H : HoistSpec} (x : Args H) : Nat := 5 + (restIdx (sel x) x.ds.size).length

def cellsF {H : HoistSpec} (x : Args H) (cs : List (BitVec 32)) (k : Nat) : List (BitVec 32) :=
  ((frontIdx (picks x) 0).take k).map (BitVec.ofNat 32) ++ (cs.take 5).drop k ++ restC x x.ds.size ++
    cs.drop (mOf x)

/-- The pick table after pass A: slot `k` holds `enc` of the pick. -/
def PickOK {H : HoistSpec} (x : Args H) (cs : List (BitVec 32)) : Prop :=
  ∀ k < 5, (cs.getD k 0#32).toNat = enc ((picks x)[k]?.getD none)

def NoColBelow (cs : List (BitVec 32)) (k : Nat) : Prop :=
  ∀ k1 j, k1 < k → k1 < j → j < 5 → cs.getD k1 0#32 ≠ 0#32 → cs.getD k1 0#32 ≠ cs.getD j 0#32

/-- ORDER's first five cells cleared (two `movq $0` and one `movl $0`). -/
def zero5 (cs : List (BitVec 32)) : List (BitVec 32) :=
  ((((cs.set 0 0#32).set 1 0#32).set 2 0#32).set 3 0#32).set 4 0#32

variable [XHost]

/-! ## The cut table -/

inductive Cut
  | entry
  | aRec (cs : List (BitVec 32))
  | aMem (cs : List (BitVec 32)) (blk : List CInfoH) (nm : List Handle)
  | cK (cs : List (BitVec 32))
  | cJ (cs : List (BitVec 32))
  | bRec (cs : List (BitVec 32))
  | fK (cs : List (BitVec 32))

/-- The memory of the body at a cut state `s` (`r14` = S, `r15` = B): ORDER with the count word `m` and the
cells `cs`. -/
def body {H : HoistSpec} (x : Args H) (s : MachineData) (m : Nat) (cs : List (BitVec 32)) : SepProp :=
  StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗
    (DeclCells s.regs.r14.toBitVec x.d ∗
      (OrderCells s.regs.r14.toBitVec ⟨x.o.ob, m, cs⟩ ∗ H.cells s.regs.r14.toBitVec x.hi))

/-- The frame at a cut (`r` = the cut's `rsp` = the entry's `rsp - 40`): the return cell, the four saved
registers, the pad, the callee's return slot and its reservation `dh`, then `B`. -/
def fr (t : MachineData) (ra : Int64) (r : BitVec 64) (dh : Nat) (B : SepProp) : SepProp :=
  ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ ((r + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((r + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((r + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion r 8 ∗ memRegion (r - 8#64) 8 ∗
    memRegion (r - 8#64 - BitVec.ofNat 64 dh) dh ∗ B

/-- What every cut after the prologue knows (the frame, the constants of the call, the bounds on N and top).
The capped text tests N against `S_DECL_CAP` and top against `S_BLOCK_CAP`, which `DeclsOK`
already bounds (`nle`, `tle`): `N ≤ 2 ^ 28` comes from the contract's `d.cap ≤ 2 ^ 28`, `top ≤ 2 ^ 32` from
`bcap32` (rev 1: `top ≤ 2 ^ 30` from the immediate C_BLOCK). -/
def Com {H : HoistSpec} (x : Args H) (dh : Nat) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  RdOK (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dh) (dh + 56) ∧
  WrOK (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dh) (dh + 56) ∧
  (ConLecheX86.F2.Prove.F10.PrepC16.prPrepC H).args x s ∧ (ConLecheX86.F2.Prove.F10.PrepC16.prPrepC H).acc x s ∧ 5 ≤ x.d.n ∧ x.d.n ≤ 2 ^ 28 ∧ x.d.top ≤ 2 ^ 32 ∧
  dh + 48 < 2 ^ 64

/-- Pass A's registers: DECL, N, ORDER, BLOCK, S_BLOCK_TOP. -/
def RegA {H : HoistSpec} (x : Args H) (s : MachineData) : Prop :=
  s.regs.r9.toBitVec = x.d.db ∧ s.regs.r10.toBitVec = BitVec.ofNat 64 x.d.n ∧ s.regs.r11.toBitVec = x.o.ob ∧
  s.regs.r12.toBitVec = x.d.bb ∧ s.regs.r13.toBitVec = BitVec.ofNat 64 x.d.top

/-- ORDER's cells `cs`: the capacity kept, cells from 5 on as at the call. -/
def Keep5 {H : HoistSpec} (x : Args H) (cs : List (BitVec 32)) : Prop :=
  cs.length = x.o.cells.length ∧ cs.drop 5 = x.o.cells.drop 5

def WalkAt {H : HoistSpec} (x : Args H) (blk : List CInfoH) (nm : List Handle) (s : MachineData) : Prop :=
  ∃ p, s.regs.rsi.toBitVec = x.d.bb + BitVec.ofNat 64 (8 * p) ∧ p ≤ x.d.top ∧
    s.regs.r8.toBitVec.toNat = x.d.top - p ∧ MembersAt x.d.bw x.d.top p (blk.drop nm.length)

def RegB {H : HoistSpec} (x : Args H) (cs : List (BitVec 32)) (s : MachineData) : Prop :=
  s.regs.r10.toBitVec = BitVec.ofNat 64 x.d.n ∧ s.regs.r11.toBitVec = x.o.ob ∧
  s.regs.r8.toBitVec = BitVec.ofNat 64 x.d.n ∧
  s.regs.rbx.toBitVec.toNat = (cs.getD 0 0#32).toNat ∧ s.regs.rbp.toBitVec.toNat = (cs.getD 1 0#32).toNat ∧
  s.regs.r12.toBitVec.toNat = (cs.getD 2 0#32).toNat ∧ s.regs.r13.toBitVec.toNat = (cs.getD 3 0#32).toNat ∧
  s.regs.rsi.toBitVec.toNat = (cs.getD 4 0#32).toNat

def cuts {H : HoistSpec} (dh : Nat) (x : Args H) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "pr_prepare"
    | .aRec _ => "pr_prepare__a_rec"
    | .aMem _ _ _ => "pr_prepare__a_mem"
    | .cK _ => "pr_prepare__c_k"
    | .cJ _ => "pr_prepare__c_j"
    | .bRec _ => "pr_prepare__b_rec"
    | .fK _ => "pr_prepare__f_k"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ConLecheX86.F2.Prove.F10.PrepC16.prPrepC H).args x s ∧ (ConLecheX86.F2.Prove.F10.PrepC16.prPrepC H).acc x s ∧
        StackAt (dh + 48) s.regs.rsp.toBitVec
    | .aRec cs => fun s => Com x dh t s ∧ RegA x s ∧ 5 ≤ s.regs.rbx.toBitVec.toNat ∧
        s.regs.rbx.toBitVec.toNat ≤ x.d.n ∧ Keep5 x cs ∧
        ∀ k < 5, (cs.getD k 0#32).toNat = pickAt x.keys x.ds.toList (s.regs.rbx.toBitVec.toNat - 5) k
    | .aMem cs blk nm => fun s => Com x dh t s ∧ RegA x s ∧ 5 ≤ s.regs.rbx.toBitVec.toNat ∧
        s.regs.rbx.toBitVec.toNat < x.d.n ∧ Keep5 x cs ∧
        (∀ k < 5, (cs.getD k 0#32).toNat = pickIn x.keys x.ds.toList (s.regs.rbx.toBitVec.toNat - 5) nm k) ∧
        (∃ nP, x.ds.toList[s.regs.rbx.toBitVec.toNat - 5]? = some (.indDecl blk nP)) ∧
        nm = (blk.take nm.length).map (·.cv.name) ∧ nm.length ≤ blk.length ∧
        s.regs.rdi.toBitVec.toNat = blk.length - nm.length ∧ blk.length < 2 ^ 18 ∧ WalkAt x blk nm s
    | .cK cs => fun s => Com x dh t s ∧ s.regs.r10.toBitVec = BitVec.ofNat 64 x.d.n ∧
        s.regs.r11.toBitVec = x.o.ob ∧ Keep5 x cs ∧ PickOK x cs ∧ s.regs.rcx.toBitVec.toNat ≤ 4 ∧
        NoColBelow cs s.regs.rcx.toBitVec.toNat
    | .cJ cs => fun s => Com x dh t s ∧ s.regs.r10.toBitVec = BitVec.ofNat 64 x.d.n ∧
        s.regs.r11.toBitVec = x.o.ob ∧ Keep5 x cs ∧ PickOK x cs ∧ s.regs.rcx.toBitVec.toNat < 4 ∧
        NoColBelow cs s.regs.rcx.toBitVec.toNat ∧
        s.regs.rax.toBitVec.toNat = (cs.getD s.regs.rcx.toBitVec.toNat 0#32).toNat ∧
        cs.getD s.regs.rcx.toBitVec.toNat 0#32 ≠ 0#32 ∧
        s.regs.rcx.toBitVec.toNat < s.regs.rdx.toBitVec.toNat ∧ s.regs.rdx.toBitVec.toNat ≤ 5 ∧
        ∀ j, s.regs.rcx.toBitVec.toNat < j → j < s.regs.rdx.toBitVec.toNat →
          cs.getD s.regs.rcx.toBitVec.toNat 0#32 ≠ cs.getD j 0#32
    | .bRec cs => fun s => Com x dh t s ∧ RegB x cs s ∧ Keep5 x cs ∧ PickOK x cs ∧ collides (picks x) = false ∧
        5 ≤ s.regs.rax.toBitVec.toNat ∧ s.regs.rax.toBitVec.toNat ≤ x.d.n ∧
        s.regs.rdx.toBitVec.toNat = 5 + (restIdx (sel x) (s.regs.rax.toBitVec.toNat - 5)).length
    | .fK cs => fun s => Com x dh t s ∧ s.regs.r11.toBitVec = x.o.ob ∧ Keep5 x cs ∧ PickOK x cs ∧
        collides (picks x) = false ∧ s.regs.rcx.toBitVec.toNat ≤ 5
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dh + 48)) (dh + 48) ∗ ((ConLecheX86.F2.Prove.F10.PrepC16.prPrepC H).pre x t.noMem ∗ R))
    | .aRec cs => fun s => SepProp.Satisfies (fr t ra s.regs.rsp.toBitVec dh (body x s x.o.m cs ∗ R))
    | .aMem cs _ _ => fun s => SepProp.Satisfies (fr t ra s.regs.rsp.toBitVec dh (body x s x.o.m cs ∗ R))
    | .cK cs => fun s => SepProp.Satisfies (fr t ra s.regs.rsp.toBitVec dh (body x s x.o.m cs ∗ R))
    | .cJ cs => fun s => SepProp.Satisfies (fr t ra s.regs.rsp.toBitVec dh (body x s x.o.m cs ∗ R))
    | .bRec cs => fun s => SepProp.Satisfies (fr t ra s.regs.rsp.toBitVec dh
        (body x s x.o.m (cellsB x cs (s.regs.rax.toBitVec.toNat - 5)) ∗ R))
    | .fK cs => fun s => SepProp.Satisfies (fr t ra s.regs.rsp.toBitVec dh
        (body x s (mOf x) (cellsF x cs s.regs.rcx.toBitVec.toNat) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 200
    | .aRec _ => fun s => 2 ^ 140 + (2 ^ 64 - s.regs.rbx.toBitVec.toNat) * 2 ^ 20
    | .aMem _ _ _ => fun s => 2 ^ 140 + (2 ^ 64 - s.regs.rbx.toBitVec.toNat - 1) * 2 ^ 20 +
        s.regs.rdi.toBitVec.toNat + 1
    | .cK _ => fun s => 2 ^ 130 + (5 - s.regs.rcx.toBitVec.toNat) * 8
    | .cJ _ => fun s => 2 ^ 130 + (4 - s.regs.rcx.toBitVec.toNat) * 8 + (7 - s.regs.rdx.toBitVec.toNat)
    | .bRec _ => fun s => 2 ^ 64 + (2 ^ 64 - s.regs.rax.toBitVec.toNat)
    | .fK _ => fun s => 7 - s.regs.rcx.toBitVec.toNat

/-! ## Helpers -/

omit [XHost] in
theorem any_frame {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

omit [XHost] in
theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame hm

/-- Drop every part of a memory fact but the frame `R`. -/
macro "give_mem " h:ident : tactic =>
  `(tactic| (replace $h := any_frame $h; repeat (first | with_reducible exact $h | replace $h := any_absorb $h)))

omit [XHost] in
/-- `a.ult b = false` on small numbers. -/
theorem ult_ofNat_false {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = false) : b ≤ a := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, decide_eq_false_iff_not] at h
  lia

omit [XHost] in
theorem zero5_length (cs : List (BitVec 32)) : (zero5 cs).length = cs.length := by simp [zero5]

omit [XHost] in
theorem zero5_drop (cs : List (BitVec 32)) : (zero5 cs).drop 5 = cs.drop 5 := by
  simp only [zero5]
  repeat rw [List.drop_set_of_lt (by lia)]

omit [XHost] in
theorem zero5_getD (cs : List (BitVec 32)) (k : Nat) (hk : k < 5) : (zero5 cs).getD k 0#32 = 0#32 := by
  simp only [zero5, List.getD_eq_getElem?_getD, List.getElem?_set]
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by lia
  rcases this with h | h | h | h | h <;> subst h <;> simp <;> split <;> rfl

omit [XHost] in
/-- The grant below the pushed words: the pad, the callee's return slot, its reservation `dh`. -/
theorem grantPad (r : BitVec 64) (dg : Nat) (hd : dg + 16 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (dg + 16)) (dg + 16) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ memRegion (r - 16#64 - BitVec.ofNat 64 dg) dg) := by
  rw [memRegion_split_top (n := 8) (by lia) hd, show dg + 16 - 8 = dg + 8 by lia]
  have ha : r - BitVec.ofNat 64 (dg + 16) = (r - 8#64) - BitVec.ofNat 64 (dg + 8) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [ha, memRegion_split_top (r := r - 8#64) (n := 8) (by lia) (by lia), show dg + 8 - 8 = dg by lia]
  have hb : r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hc : r - 8#64 - BitVec.ofNat 64 (dg + 8) = r - 16#64 - BitVec.ofNat 64 dg := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [hb, hc]

theorem prPrepC_pre {H : HoistSpec} (x : Args H) (t : MachineData) :
    (ConLecheX86.F2.Prove.F10.PrepC16.prPrepC H).pre x t = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      (DeclCells t.regs.r14.toBitVec x.d ∗ (OrderCells t.regs.r14.toBitVec x.o ∗ H.cells t.regs.r14.toBitVec x.hi))) :=
  rfl

end ConLecheX86.F2.Prove.F10.PrepareC16
