import ConLecheX86.F2.Prove.Walk.WkLaw
import ConLecheX86.F2.Prove.Walk.WkCode

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Hand.Kept.SlotTab ConLecheX86.Hand.Kept.WkTab
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Wn.Look
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

def slotA (S : BitVec 64) (j : Nat) : BitVec 64 := S + wkOff j * 8#64 + 278921216#64

theorem eighth {n : Nat} (hn : n < 2 ^ 32) : BitVec.ofNat 64 (16 * n) >>> 3 = BitVec.ofNat 64 (2 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  lia

theorem place_first {j : Nat} (hj : j < 16384) : WkPlace j ∧ (∀ S : BitVec 64, S + BitVec.ofNat 64 (16 * j) + 58265728#64 = slotA S j) ∧
    BitVec.ofNat 64 (16 * j) >>> 3 + 18446744073681969680#64 = wkOff j := by
  refine ⟨by unfold WkPlace wkFront; lia, fun S => ?_, ?_⟩
  · rw [slotA, off_front S (by unfold wkFront; lia)]
    unfold oWk1
    generalize BitVec.ofNat 64 (16 * j) = a
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · unfold wkOff wkFront
    rw [ite_eq_left hj, eighth (by lia)]
    generalize BitVec.ofNat 64 (2 * j) = a
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem place_entry {e : Nat} (he : e < 8388608) : WkPlace (16384 + e) ∧ (∀ S : BitVec 64, S + 7248805888#64 + BitVec.ofNat 64 (16 * e) = slotA S (16384 + e)) ∧
    BitVec.ofNat 64 (16 * e) >>> 3 + 871235584#64 = wkOff (16384 + e) := by
  refine ⟨by unfold WkPlace wkFront wkArea; lia, fun S => ?_, ?_⟩
  · rw [slotA, off_back S (by unfold wkFront; lia)]
    unfold oWk wkFront
    rw [show 16384 + e - 16384 = e by lia]
  · unfold wkOff wkFront
    rw [ite_eq_right (by lia), show 16384 + e - 16384 = e by lia, eighth (by lia)]

def ndA (S : BitVec 64) (m : Nat) : BitVec 64 := S + oNd + BitVec.ofNat 64 (4 * m)

/-! ## The contract -/

abbrev setWk (c : NumSt) (w : WkSt) : NumSt := ⟨c.num, c.old, c.wn, w⟩

structure Args where
  q : Rest
  args : Array Handle
  n : Nat
  B : Nat
  st : Store
  e : Nat
  d : Nat
  c : NumSt

structure Out (x : Args) (t s : MachineData) (w : WkSt) : Prop where
  ok : WkOK x.c.num w
  inv : WkInv x.q x.args x.n x.B x.st x.c.num w
  hit : s.regs.rax.toBitVec ≠ 0#64 → ∃ r : BitVec 32, s.regs.rax.toBitVec = r.setWidth 64 ∧ Says x.q x.args x.n x.B x.st x.e x.d r
  mark : w.mark = x.c.wk.mark
  place : s.regs.rax.toBitVec = 0#64 → s.regs.rcx = t.regs.rcx ∨ ∃ j, WkPlace j ∧ s.regs.rcx.toBitVec = wkOff j

def lookC [XHost] : Contract Args where
  pre x t := NumCells t.regs.r14.toBitVec x.c
  args x t := NumOK x.c ∧ 1 ≤ x.c.num ∧ WkInv x.q x.args x.n x.B x.st x.c.num x.c.wk ∧ x.e < 2 ^ 32 ∧ x.d < satLbr ∧ t.regs.rdx.toBitVec = keyN x.e x.d x.c.num
  post x t s := ∃∗ w : WkSt, ⌜Out x t s w⌝ ∗ NumCells t.regs.r14.toBitVec (setWk x.c w)
  res _ t s := s.regs.rdi = t.regs.rdi ∧ s.regs.rdx = t.regs.rdx
  ends _ _ _ _ := False
  acc _ t := WrOK t.regs.r14.toBitVec 4096 ∧ WkAcc t.regs.r14.toBitVec

def LookRuns [XHost] : Prop :=
  ∀ (x : Args) (R : SepProp) (ra : Int64) (t : MachineData), lookC.args x t.noMem → lookC.acc x t.noMem → t.df = false → StackOK 16 t →
    (t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 16 ∗ (NumCells t.regs.r14.toBitVec x.c ∗ R)) →
      Runs (Kraken.Labels.label! "wk_look") t (lookC.Outcome 16 x R ra t)

structure PArgs where
  P : Nat → Nat → BitVec 32 → Prop
  e : Nat
  d : Nat
  c : NumSt

def PInv (P : Nat → Nat → BitVec 32 → Prop) (N : Nat) (w : WkSt) : Prop :=
  ∀ p, IsSlot w.tab p → ∀ e d, kW w.tab p = keyN e d N → e < 2 ^ 32 → d < satLbr → w.cnt (aW w.tab p) → P e d (aRes (aW w.tab p))

structure POut (x : PArgs) (t s : MachineData) (w : WkSt) : Prop where
  ok : WkOK x.c.num w
  inv : PInv x.P x.c.num w
  hit : s.regs.rax.toBitVec ≠ 0#64 → ∃ r : BitVec 32, s.regs.rax.toBitVec = r.setWidth 64 ∧ x.P x.e x.d r
  mark : w.mark = x.c.wk.mark
  place : s.regs.rax.toBitVec = 0#64 → s.regs.rcx = t.regs.rcx ∨ ∃ j, WkPlace j ∧ s.regs.rcx.toBitVec = wkOff j

def lookPC [XHost] : Contract PArgs where
  pre x t := NumCells t.regs.r14.toBitVec x.c
  args x t := NumOK x.c ∧ 1 ≤ x.c.num ∧ PInv x.P x.c.num x.c.wk ∧ x.e < 2 ^ 32 ∧ x.d < satLbr ∧ t.regs.rdx.toBitVec = keyN x.e x.d x.c.num
  post x t s := ∃∗ w : WkSt, ⌜POut x t s w⌝ ∗ NumCells t.regs.r14.toBitVec (setWk x.c w)
  res _ t s := s.regs.rdi = t.regs.rdi ∧ s.regs.rdx = t.regs.rdx
  ends _ _ _ _ := False
  acc _ t := WrOK t.regs.r14.toBitVec 4096 ∧ WkAcc t.regs.r14.toBitVec

def PLookRuns [XHost] : Prop :=
  ∀ (x : PArgs) (R : SepProp) (ra : Int64) (t : MachineData), lookPC.args x t.noMem → lookPC.acc x t.noMem → t.df = false → StackOK 16 t →
    (t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 16 ∗ (NumCells t.regs.r14.toBitVec x.c ∗ R)) →
      Runs (Kraken.Labels.label! "wk_look") t (lookPC.Outcome 16 x R ra t)

def Args.free (x : Args) : PArgs := ⟨Says x.q x.args x.n x.B x.st, x.e, x.d, x.c⟩

theorem lookRuns_of [XHost] (h : PLookRuns) : LookRuns := by
  intro x R ra t hargs hacc hdf hstk hmem
  refine Runs.mono (h x.free R ra t hargs hacc hdf hstk hmem) (fun st ho => ?_)
  rcases ho with ⟨h1, ⟨h2, h3, h4, h5⟩, h6, h7⟩ | ⟨h1, -⟩
  · refine Or.inl ⟨h1, ⟨h2, h3, h4, ?_⟩, h6, h7⟩
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Satisfies.mono (sepConj_mono_left ?_) h) h) h5
    refine sepExists_elim (fun w => SepProp.pure_elim (fun ho => ?_))
    have ho' : Out x t.noMem st.data.noMem w := ⟨ho.ok, ho.inv, ho.hit, ho.mark, ho.place⟩
    refine entails_trans (SepProp.pure_intro ho') ?_
    exact sepExists_intro (P := fun w' => ⌜Out x t.noMem st.data.noMem w'⌝ ∗ NumCells t.regs.r14.toBitVec (setWk x.c w')) w
  · exact h1.elim

end ConLecheX86.F2.Prove.Walk.Wn.Look
