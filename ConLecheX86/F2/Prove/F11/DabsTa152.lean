import ConLecheX86.F2.Prove.Walk.WkFull
import ConLecheX86.F2.Prove.Walk.DoorBack
import ConLecheX86.F2.Prove.Walk.DoorAgain
import ConLecheX86.F2.Prove.Walk.WholeLend
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DabsGo152Cuts
import ConLecheX86.F2.Prove.F11.Code.IbTargetAbs
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.Prove.F11.TierLend
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.Prove.Store.MkApp
import ConLecheX86.Prove.Store.StoreTables
import ConLecheX86.Prove.Walk.Wrap
import X86WP.Heap.Store
import X86WP.Heap.LendContract
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Walk.BwClear
import ConLecheX86.F2.Prove.Walk.KeyMemo

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Heap.Lend X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ConLecheX86.F2.Prove.F11.TargetAbs
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.TargetAbs

namespace Ta152

open ConLecheX86.F2.Prove.F11.Code.IbTargetAbs
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.Walk.Wn (numCells_ents setEnts setEnts_ok NumSt NumOK NumCells NumAcc numW numW_toNat)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Memo Says bwClearC raise_lt raise_ge)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW OutcomeW Again again_exit wpS_callDoor leafCode numCells_two setMark setMark_ok area_step meetsW_lend)
open ConLecheX86.F2.Prove.F11.TargetAbs.Go152 (AbsFull AbsWhole AfterW)

theorem any_frame' {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

theorem any_absorb' {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame' hm

/-- Opening a `lendC` post: the lent part `D` beside four existentials and a pure fact. -/
theorem sat_open4 {β γ δ ε : Type} {A B D F : SepProp} {φ : β → γ → δ → ε → Prop}
    {C : β → γ → δ → ε → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((D ∗ (∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d)) ∗ F)) :
    ∃ a b c d, φ a b c d ∧ m ⊨ A ∗ B ∗ ((D ∗ C a b c d) ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepConj_sepExists, sepExists_sepConj] at hh
  obtain ⟨a, b, c, d, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_pure_left_comm, sepConj_assoc (⌜φ a b c d⌝), sepConj_pure_left_comm,
    sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, d, hh.1, h, hh.2, hk⟩

theorem sat_openL4 {β γ δ ε : Type} {A D F : SepProp} {φ : β → γ → δ → ε → Prop} {C : β → γ → δ → ε → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ ((D ∗ (∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d)) ∗ F)) : ∃ a b c d, φ a b c d ∧ m ⊨ A ∗ ((D ∗ C a b c d) ∗ F) := by
  have h := sat_open4 (A := A) (B := emp) (D := D) (F := F) (φ := φ) (C := C) (by rw [emp_sepConj]; exact hm)
  simp only [emp_sepConj] at h
  exact h

/-- **The frame**: the saved `r13` at `rsp - 8`, the 8 unused bytes of the 48-byte frame at `rsp - 16`, the
40-byte context block at `rsp - 56`, and the rest of the stack area below it. -/
theorem area_fr (lo r : BitVec 64) (h : lo.toNat + 56 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 56#64) 40 ∗
        memRegion lo (r.toNat - 56 - lo.toNat))) := by
  have hr := r.isLt
  have hl := lo.isLt
  have e : r.toNat - lo.toNat = r.toNat - 56 - lo.toNat + 40 + 8 + 8 := by lia
  rw [e, memRegion_split lo _ 8 (by lia), memRegion_split lo _ 8 (by lia),
    memRegion_split lo _ 40 (by lia)]
  have a1 : lo + BitVec.ofNat 64 (r.toNat - 56 - lo.toNat) = r - 56#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have a2 : lo + BitVec.ofNat 64 (r.toNat - 56 - lo.toNat + 40) = r - 16#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have a3 : lo + BitVec.ofNat 64 (r.toNat - 56 - lo.toNat + 40 + 8) = r - 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [a1, a2, a3]
  ac_rfl

/-- **The callee's return cell** taken off the top of what is left of the stack area at `rsp = r - 56`. -/
theorem area_call (lo r : BitVec 64) (h : lo.toNat + 64 ≤ r.toNat) :
    memRegion lo (r.toNat - 56 - lo.toNat) =
      memRegion (r - 64#64) 8 ∗ memRegion lo (r.toNat - 64 - lo.toNat) := by
  have hr := r.isLt
  have hl := lo.isLt
  have e : r.toNat - 56 - lo.toNat = r.toNat - 64 - lo.toNat + 8 := by lia
  have a1 : lo + BitVec.ofNat 64 (r.toNat - 64 - lo.toNat) = r - 64#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e, memRegion_split lo _ 8 (by lia), a1]
  ac_rfl

/-- **The callee's return cell** off the top of the stack area at the caller's own stack pointer. -/
theorem area_ret8 (lo r : BitVec 64) (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e8 : (r - 8#64).toNat = r.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have a1 : lo + BitVec.ofNat 64 (r.toNat - 8 - lo.toNat) = r - 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e8, show r.toNat - lo.toNat = r.toNat - 8 - lo.toNat + 8 from by lia,
    memRegion_split lo _ 8 (by lia), a1]
  ac_rfl

/-- A word list handed back as the bytes it occupies. -/
theorem words64_memRegion : ∀ (ws : List (BitVec 64)) (a : BitVec 64), 8 * ws.length ≤ 2 ^ 64 →
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length)
  | [], a, _ => by
    rw [pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact entails_refl _
  | w :: ws, a, h => by
    simp only [List.length_cons] at h ⊢
    rw [pointsToWords64_cons, show 8 * (ws.length + 1) = 8 + 8 * ws.length from by lia,
      memRegion_split a 8 (8 * ws.length) (by lia)]
    exact sepConj_mono (pointsTo64_memRegion a w)
      (words64_memRegion ws (a + BitVec.ofNat 64 8) (by lia))

/-- The 40 bytes of the context block as the five words the five stores write. -/
theorem region40_cells (a : BitVec 64) :
    memRegion a 40 = memRegion a 8 ∗ (memRegion (a + 8#64) 8 ∗ (memRegion (a + 16#64) 8 ∗
      (memRegion (a + 24#64) 8 ∗ memRegion (a + 32#64) 8))) := by
  have a2 : a + 8#64 + 8#64 = a + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a3 : a + 16#64 + 8#64 = a + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a4 : a + 24#64 + 8#64 = a + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : memRegion (a + 24#64) 16 = memRegion (a + 24#64) 8 ∗ memRegion (a + 32#64) 8 := by
    have h := memRegion_split (a + 24#64) 8 8 (by lia)
    rw [a4] at h; simpa using h
  have e3 : memRegion (a + 16#64) 24 = memRegion (a + 16#64) 8 ∗ memRegion (a + 24#64) 16 := by
    have h := memRegion_split (a + 16#64) 8 16 (by lia)
    rw [a3] at h; simpa using h
  have e2 : memRegion (a + 8#64) 32 = memRegion (a + 8#64) 8 ∗ memRegion (a + 16#64) 24 := by
    have h := memRegion_split (a + 8#64) 8 24 (by lia)
    rw [a2] at h; simpa using h
  have e1 : memRegion a 40 = memRegion a 8 ∗ memRegion (a + 8#64) 32 := by
    simpa using memRegion_split a 8 32 (by lia)
  rw [e1, e2, e3, e4]

/-- **The frame given back**: the saved `r13` cell, the 8 unused bytes, the context block and the callee's
return cell, folded back into the stack area the contract hands over at the return. -/
theorem frame_join (lo r v : BitVec 64) (cw : List (BitVec 64)) (hcw : cw.length = 5)
    (h : lo.toNat + 64 ≤ r.toNat) :
    (((r - 8#64) ↦₆₄ v) ∗ (memRegion (r - 16#64) 8 ∗ (((r - 56#64) ↦₆₄* cw) ∗
        (memRegion (r - 64#64) 8 ∗ memRegion lo (r.toNat - 64 - lo.toNat))))) ⊢
      memRegion lo (r.toNat - lo.toNat) := by
  rw [area_fr lo r (by lia), area_call lo r h]
  refine sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (entails_refl _)
    (sepConj_mono ?_ (entails_refl _)))
  have h5 := words64_memRegion cw (r - 56#64) (by rw [hcw]; lia)
  rw [hcw] at h5
  simpa using h5

/-- The five words of the context block as the five stores leave them. -/
theorem ctx_cells (a : BitVec 64) (w0 w1 w2 w3 w4 : BitVec 64) :
    (a ↦₆₄* [w0, w1, w2, w3, w4]) =
      ((a ↦₆₄ w0) ∗ ((a + 8#64) ↦₆₄ w1) ∗ ((a + 16#64) ↦₆₄ w2) ∗ ((a + 24#64) ↦₆₄ w3) ∗
        ((a + 32#64) ↦₆₄ w4)) := by
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
  rw [show a + 8#64 + 8#64 + 8#64 + 8#64 = a + 32#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show a + 8#64 + 8#64 + 8#64 = a + 24#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show a + 8#64 + 8#64 = a + 16#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

/-- The stack area in the pieces the entry's own stores use: the saved `r13` cell at `r - 8`, the 8 unused
bytes at `r - 16`, the five words of the context block from `r - 56` up, and the rest below. -/
theorem area_fr7 (lo r : BitVec 64) (h : lo.toNat + 56 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 56#64) 8 ∗
        (memRegion (r - 48#64) 8 ∗ (memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
          (memRegion (r - 24#64) 8 ∗ memRegion lo (r.toNat - 56 - lo.toNat))))))) := by
  rw [area_fr lo r h, region40_cells (r - 56#64),
    show r - 56#64 + 8#64 = r - 48#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 56#64 + 16#64 = r - 40#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 56#64 + 24#64 = r - 32#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 56#64 + 32#64 = r - 24#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  ac_rfl

/-- The context block as the five cells the five stores leave, at the addresses the stepped code computes. -/
theorem ctx_cells7 (r : BitVec 64) (w0 w1 w2 w3 w4 : BitVec 64) :
    ((r - 56#64) ↦₆₄* [w0, w1, w2, w3, w4]) =
      ((r - 56#64) ↦₆₄ w0) ∗ (((r - 48#64) ↦₆₄ w1) ∗ (((r - 40#64) ↦₆₄ w2) ∗
        (((r - 32#64) ↦₆₄ w3) ∗ ((r - 24#64) ↦₆₄ w4)))) := by
  rw [ctx_cells (r - 56#64), show r - 56#64 + 8#64 = r - 48#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 56#64 + 16#64 = r - 40#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 56#64 + 24#64 = r - 32#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 56#64 + 32#64 = r - 24#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

def Frame (t : MachineData) (sp : BitVec 64) : SepProp :=
  ((sp + 112#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((sp + 104#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((sp + 96#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((sp + 88#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    ((sp + 80#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ ((sp + 72#64) ↦₆₄ t.regs.rsi.toBitVec) ∗ ((sp + 64#64) ↦₆₄ t.regs.rdx.toBitVec) ∗ ((sp + 56#64) ↦₆₄ t.regs.rcx.toBitVec) ∗ memRegion (sp + 48#64) 8

theorem fr_addr (r : BitVec 64) (a b : Nat) (h : a + b = 120) : r - 120#64 + BitVec.ofNat 64 b = r - BitVec.ofNat 64 a := by
  rw [show (120#64 : BitVec 64) = BitVec.ofNat 64 a + BitVec.ofNat 64 b by rw [BitVec.ofNat_add_ofNat, h], ← BitVec.sub_sub]
  exact BitVec.sub_add_cancel _ _

theorem frame_r (t : MachineData) (r : BitVec 64) : Frame t (r - 120#64) =
    (((r - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
      ((r - 40#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ ((r - 48#64) ↦₆₄ t.regs.rsi.toBitVec) ∗ ((r - 56#64) ↦₆₄ t.regs.rdx.toBitVec) ∗ ((r - 64#64) ↦₆₄ t.regs.rcx.toBitVec) ∗ memRegion (r - 72#64) 8) := by
  unfold Frame
  rw [fr_addr r 8 112 rfl, fr_addr r 16 104 rfl, fr_addr r 24 96 rfl, fr_addr r 32 88 rfl, fr_addr r 40 80 rfl, fr_addr r 48 72 rfl, fr_addr r 56 64 rfl, fr_addr r 64 56 rfl, fr_addr r 72 48 rfl]

theorem ctx_r (r : BitVec 64) (w0 w1 w2 w3 w4 : BitVec 64) : ((r - 120#64) ↦₆₄* [w0, w1, w2, w3, w4]) =
    (((r - 120#64) ↦₆₄ w0) ∗ ((r - 112#64) ↦₆₄ w1) ∗ ((r - 104#64) ↦₆₄ w2) ∗ ((r - 96#64) ↦₆₄ w3) ∗ ((r - 88#64) ↦₆₄ w4)) := by
  rw [ctx_cells, fr_addr r 112 8 rfl, fr_addr r 104 16 rfl, fr_addr r 96 24 rfl, fr_addr r 88 32 rfl]

theorem area_door (lo r : BitVec 64) (h : lo.toNat + 120 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 40#64) 8 ∗ (memRegion (r - 48#64) 8 ∗ (memRegion (r - 56#64) 8 ∗
        (memRegion (r - 64#64) 8 ∗ (memRegion (r - 72#64) 8 ∗ (memRegion (r - 80#64) 8 ∗ (memRegion (r - 88#64) 8 ∗ (memRegion (r - 96#64) 8 ∗ (memRegion (r - 104#64) 8 ∗ (memRegion (r - 112#64) 8 ∗
          (memRegion (r - 120#64) 8 ∗ memRegion lo ((r - 120#64).toNat - lo.toNat))))))))))))))) := by
  have h0 := area_step (lo := lo) (r := r) 0 8 rfl (by lia)
  rw [show r - BitVec.ofNat 64 0 = r from BitVec.sub_zero r] at h0
  rw [h0, area_step 8 16 rfl (by lia), area_step 16 24 rfl (by lia), area_step 24 32 rfl (by lia), area_step 32 40 rfl (by lia), area_step 40 48 rfl (by lia), area_step 48 56 rfl (by lia),
    area_step 56 64 rfl (by lia), area_step 64 72 rfl (by lia), area_step 72 80 rfl (by lia), area_step 80 88 rfl (by lia), area_step 88 96 rfl (by lia), area_step 96 104 rfl (by lia),
    area_step 104 112 rfl (by lia), area_step 112 120 rfl (by lia)]

theorem area_callN (lo r : BitVec 64) (h : lo.toNat + 128 ≤ r.toNat) :
    memRegion lo ((r - 120#64).toNat - lo.toNat) = memRegion (r - 128#64) 8 ∗ memRegion lo ((r - 128#64).toNat - lo.toNat) := area_step 120 128 rfl h

theorem area_step_sp (lo sp : BitVec 64) (h : lo.toNat + 8 ≤ sp.toNat) : memRegion lo (sp.toNat - lo.toNat) = memRegion (sp - 8#64) 8 ∗ memRegion lo ((sp - 8#64).toNat - lo.toNat) := by
  have h0 := area_step (lo := lo) (r := sp) 0 8 rfl (by lia)
  rwa [show sp - BitVec.ofNat 64 0 = sp from BitVec.sub_zero sp] at h0

theorem area_turn (lo r : BitVec 64) (h : lo.toNat + 192 ≤ r.toNat) :
    memRegion lo ((r - 120#64).toNat - lo.toNat) = memRegion (r - 128#64) 8 ∗ (memRegion (r - 192#64) 64 ∗ memRegion lo ((r - 192#64).toNat - lo.toNat)) := by
  have hr := r.isLt
  have e1 : (r - 128#64).toNat = r.toNat - 128 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e2 : (r - 192#64).toNat = r.toNat - 192 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have h1 := memRegion_split_below (lo := lo) (r := r - 128#64) (n := 64) (by lia)
  rw [area_callN lo r (by lia), h1, show r - 128#64 - BitVec.ofNat 64 64 = r - 192#64 by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia, e1, e2, show r.toNat - 128 - 64 = r.toNat - 192 by lia]

theorem pts32_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (unpack32 v)
  rw [← pointsTo32_eq_pointsToBytes] at h
  exact h

theorem word_two (sp : BitVec 64) : memRegion (sp + 40#64) 8 = (memRegion (sp + 40#64) 4 ∗ memRegion (sp + 44#64) 4) := by
  rw [show (8 : Nat) = 4 + 4 from rfl, memRegion_split _ 4 4 (by lia), show sp + 40#64 + BitVec.ofNat 64 4 = sp + 44#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

theorem door_area (t : MachineData) (lo r : BitVec 64) (h : lo.toNat + 120 ≤ r.toNat) (e : BitVec 32) (w0 w1 w2 w3 w4 : BitVec 64) :
    Frame t (r - 120#64) ∗ ((((r - 120#64) + 40#64) ↦₃₂ e) ∗ (memRegion ((r - 120#64) + 44#64) 4 ∗ (((r - 120#64) ↦₆₄* [w0, w1, w2, w3, w4]) ∗ memRegion lo ((r - 120#64).toNat - lo.toNat)))) ⊢
      memRegion lo (r.toNat - lo.toNat) := by
  rw [area_door lo r h, frame_r, ctx_r]
  have h80 : memRegion (r - 80#64) 8 = (memRegion ((r - 120#64) + 40#64) 4 ∗ memRegion ((r - 120#64) + 44#64) 4) := by rw [← word_two, fr_addr r 80 40 rfl]
  rw [h80]
  have q : ∀ (a v : BitVec 64), (a ↦₆₄ v) ⊢ memRegion a 8 := pointsTo64_memRegion
  have hw := sepConj_mono (q (r - 8#64) t.regs.rbx.toBitVec) (sepConj_mono (q (r - 16#64) t.regs.rbp.toBitVec) (sepConj_mono (q (r - 24#64) t.regs.r12.toBitVec)
    (sepConj_mono (q (r - 32#64) t.regs.r13.toBitVec) (sepConj_mono (q (r - 40#64) t.regs.rdi.toBitVec) (sepConj_mono (q (r - 48#64) t.regs.rsi.toBitVec)
      (sepConj_mono (q (r - 56#64) t.regs.rdx.toBitVec) (sepConj_mono_left (Q := memRegion (r - 72#64) 8) (q (r - 64#64) t.regs.rcx.toBitVec))))))))
  have hc := sepConj_mono (q (r - 120#64) w0) (sepConj_mono (q (r - 112#64) w1) (sepConj_mono (q (r - 104#64) w2) (sepConj_mono (q (r - 96#64) w3) (q (r - 88#64) w4))))
  refine entails_trans (sepConj_mono hw (sepConj_mono (pts32_region _ e) (sepConj_mono_right (sepConj_mono_left hc)))) (Entails.of_eq ?_)
  ac_rfl

theorem door_area_sp (t : MachineData) (lo sp : BitVec 64) (h : lo.toNat + 120 ≤ (sp + 120#64).toNat) (e : BitVec 32) (w0 w1 w2 w3 w4 : BitVec 64) :
    Frame t sp ∗ (((sp + 40#64) ↦₃₂ e) ∗ (memRegion (sp + 44#64) 4 ∗ ((sp ↦₆₄* [w0, w1, w2, w3, w4]) ∗ memRegion lo (sp.toNat - lo.toNat)))) ⊢ memRegion lo ((sp + 120#64).toNat - lo.toNat) := by
  have h1 := door_area t lo (sp + 120#64) h e w0 w1 w2 w3 w4
  rwa [show sp + 120#64 - 120#64 = sp from BitVec.add_sub_cancel _ _] at h1

/-! ## `NoRO` of the cells the caller keeps of the walk's post -/

theorem storeCells_noRO (B S : BitVec 64) (img : StoreImg2) : SepProp.NoRO (StoreCells2 B S img) := by
  have w32 : ∀ (vs : List (BitVec 32)) (a : BitVec 64), SepProp.NoRO (X86WP.Heap.pointsToWords32 a vs) := by
    intro vs
    induction vs with
    | nil => intro a; exact SepProp.NoRO.emp
    | cons v vs ih => intro a; exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)
  have w32' : ∀ (vs : List (BitVec 32)) (a : BitVec 64),
      SepProp.NoRO (ConLecheX86.Prove.Store.pointsToWords32 a vs) := by
    intro vs
    induction vs with
    | nil => intro a; exact SepProp.NoRO.emp
    | cons v vs ih => intro a; exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)
  unfold StoreCells2 HotCellsLam2 HotCellsPi2 HotCellsApp2
  repeat (first | exact SepProp.NoRO.pointsTo64 _ _ | exact SepProp.NoRO.pointsTo32 _ _ | exact w32' _ _ | exact w32 _ _ | refine SepProp.NoRO.sepConj ?_ ?_)

theorem numW_step (N : Nat) : numW N + 65536#32 = numW (N + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [numW, BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

theorem numW_turn {N : Nat} (hN : N < 2 ^ 16) (h : ¬ N + 1 < 2 ^ 16) : numW N + 65536#32 = numW 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, numW_toNat hN, numW_toNat (by decide), show N = 65535 by lia]
  rfl

/-- A read-only assertion is lent as itself (its heaps are read-only byte cells already). -/
theorem lends_roPlain {P : SepProp} (hP : ROPlain P) : Lends P P := by
  intro h hh
  obtain ⟨hc, hm⟩ := hP h hh
  refine ⟨h, Heap.empty, Heap.disjoint_empty h, (Heap.union_empty h).symm, Plain.of_mapped hm, h, hh,
    ⟨fun a c hca => ?_, hm⟩⟩
  obtain ⟨b, rfl⟩ := hc a c hca
  exact roImage_of_ro hca

variable [XHost]

theorem wpS_pure1 {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B C F : SepProp} (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ (C ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F))) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := hm
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

theorem wpS_open4 {β γ δ ε : Type} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {A B D F : SepProp}
    {φ : β → γ → δ → ε → Prop} {C : β → γ → δ → ε → SepProp}
    (h : ∀ a b c d, φ a b c d → wpS p Q E s (Satisfies (A ∗ B ∗ ((D ∗ C a b c d) ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((D ∗ (∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d)) ∗ F))) :=
  fun m hm => let ⟨a, b, c, d, hφ, hm'⟩ := sat_open4 hm; h a b c d hφ m hm'

theorem wpS_openL4 {β γ δ ε : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {A D F : SepProp} {φ : β → γ → δ → ε → Prop} {C : β → γ → δ → ε → SepProp}
    (h : ∀ a b c d, φ a b c d → wpS p Q E s (Satisfies (A ∗ ((D ∗ C a b c d) ∗ F)))) : wpS p Q E s (Satisfies (A ∗ ((D ∗ (∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d)) ∗ F))) :=
  fun m hm => let ⟨a, b, c, d, hφ, hm'⟩ := sat_openL4 hm; h a b c d hφ m hm'

/-! ## The walk called with the context block lent read-only -/

/-- What the entry OWNS of the records the walk reads: the context block it wrote (writable, in its own frame)
and the two read-only lists its caller lent it. -/
def goOwn {V : Tables2} (y : GoArgs V) : SepProp :=
  (y.ctx ↦₆₄* ctxWords y.ms y.p.k y.lvls y.hl y.hv.length) ∗ ((y.ms ↦₆₄ᵣ* y.msw) ∗ (y.hl ↦₃₂ᵣ* y.hv))

theorem lends_goOwn {V : Tables2} (y : GoArgs V) : Lends (goOwn y) y.ctxCells := by
  unfold goOwn ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells
  exact Lends.sepConj (Lends.pointsToWords64 _ _)
    (lends_roPlain ((ROPlain.pointsToWords64RO _ _).sepConj (roPlain_words32RO _ _)))

def goY {V : Tables2} (x : TaArgs V) (ctx : BitVec 64) (c : NumSt) :
    GoArgs V :=
  ⟨x.st, x.img, x.vi, x.p, x.lvls, ctx, shMembers x.hdr, x.msw, x.hl, x.hv, x.lim, c, c.num, .own 0, x.lo⟩

/-- The rest of the walk's `pre`: everything but the records. -/
def goRest {V : Tables2} (y : GoArgs V) (t : MachineData) : SepProp :=
  StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.img ∗ V.cells t.regs.r14.toBitVec y.vi ∗
    KWalkCells t.regs.r14.toBitVec y.lim y.nst ∗
    memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)

/-- What the caller keeps of the walk's `post`: all of it but the records (which come back as `goOwn`). -/
def goKeep {V : Tables2} (y : GoArgs V) (t s : MachineData) : SepProp :=
  ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ nst' : NumSt,
    ⌜taw y.names y.lvls y.holes t.regs.rdi.toBitVec.toNat y.st = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 y.img img' ∧
      AbsM y.names y.lvls y.holes st' y.num nst' ∧ nst'.old = y.nst.old ∧ nst'.wk.mark = y.nst.wk.mark⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      KWalkCells t.regs.r14.toBitVec y.lim nst' ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat))

/-- **The walk's contract with the context block lent**: the caller hands `goOwn` over as the read-only
`ctxCells` and has it back, writable, at the return (`X86WP.Heap.meets_lend`). -/
def goLendC (V : Tables2) (dm : Nat) : Contract (GoArgs V) :=
  lendC (goC V dm) (fun y _ => goOwn y) goRest goKeep

def goLeft {V : Tables2} (y : GoArgs V) (B S rsp : BitVec 64) (e : Nat) : SepProp :=
  ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ nst' : NumSt,
    ⌜AbsLeft y.names y.lvls y.holes e y.st st' ∧ StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc S vi' ∧ Grow2 y.img img' ∧ AfterW y st' nst'⌝ ∗
    (StoreCells2 B S img' ∗ V.cells S vi' ∗ KWalkCells S y.lim nst' ∗ memRegion y.lo (rsp.toNat - y.lo.toNat))

def goLendX {V : Tables2} (y : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  (st.pc = Kraken.Labels.label! "wk_own_full" ∧ st.data.regs.r14 = t.regs.r14 ∧ st.data.regs.r15 = t.regs.r15 ∧ st.data.df = false) ∧
    (st.data.dmem ⊨ goOwn y ∗ (((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
      goLeft y t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec t.regs.rdi.toBitVec.toNat) ∗ R))

theorem whole_left {V : Tables2} (y : GoArgs V) (B S rsp : BitVec 64) (e : Nat) : AbsWhole y B S rsp e ⊢ goLeft y B S rsp e ∗ anyHeap := by
  unfold AbsWhole goLeft
  refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => sepExists_elim fun ws' => pure_elim fun hφ => ?_
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro st'))
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro img'))
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro vi'))
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro ws'))
  refine entails_trans ?_ (sepConj_mono_left (pure_intro hφ))
  refine entails_trans ?_ (sepConj_mono_right (entails_anyHeap y.ctxCells))
  xent

theorem goLend_meetsW {V : Tables2} {dm : Nat} (hgo : MeetsW (goC V dm) AbsFull 0 (Kraken.Labels.label! "ib_target_abs_go")) :
    MeetsW (goLendC V dm) goLendX 0 (Kraken.Labels.label! "ib_target_abs_go") := by
  refine meetsW_lend hgo (fun y _ => goOwn y) (fun y _ => y.ctxCells) goRest goKeep
    (fun y _ => lends_goOwn y) (fun y t => ?_) (fun y t s => ?_) (fun y t s => ?_)
    (fun _ _ t st => st.pc = Kraken.Labels.label! "wk_own_full" ∧ st.data.regs.r14 = t.regs.r14 ∧ st.data.regs.r15 = t.regs.r15 ∧ st.data.df = false)
    (fun y ra t => (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
      goLeft y t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec t.regs.rdi.toBitVec.toNat) (fun y R ra t st hx => ?_) (fun y ra t => ?_)
  · simp only [goC, goRest]
    xent
  · simp only [goC, goKeep]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' =>
      sepExists_elim fun ws' => pure_elim fun hφ => ?_
    refine entails_trans ?_ (sepConj_mono_left (sepExists_intro st'))
    refine entails_trans ?_ (sepConj_mono_left (sepExists_intro img'))
    refine entails_trans ?_ (sepConj_mono_left (sepExists_intro vi'))
    refine entails_trans ?_ (sepConj_mono_left (sepExists_intro ws'))
    refine entails_trans ?_ (sepConj_mono_left (pure_intro hφ))
    refine entails_trans ?_ (sepConj_mono_right (entails_anyHeap y.ctxCells))
    xent
  · simp only [goKeep]
    refine SepProp.NoRO.sepExists fun st' => SepProp.NoRO.sepExists fun img' =>
      SepProp.NoRO.sepExists fun vi' => SepProp.NoRO.sepExists fun ws' => ?_
    exact (SepProp.NoRO.pure _).sepConj ((storeCells_noRO _ _ _).sepConj ((V.noro _ _).sepConj
      ((kwalkCells_noRO _ _ _).sepConj (SepProp.NoRO.memRegion _ _))))
  · obtain ⟨h1, h2, h3, h4, hm⟩ := hx
    refine ⟨⟨h1, h2, h3, h4⟩, Satisfies.mono (entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (whole_left y _ _ _ _)))) (Entails.of_eq ?_)) hm⟩
    ac_rfl
  · unfold goLeft
    refine (SepProp.NoRO.pointsTo64 _ _).sepConj ((SepProp.NoRO.memRegion _ _).sepConj (SepProp.NoRO.sepExists fun st' => SepProp.NoRO.sepExists fun img' =>
      SepProp.NoRO.sepExists fun vi' => SepProp.NoRO.sepExists fun ws' => ?_))
    exact (SepProp.NoRO.pure _).sepConj ((storeCells_noRO _ _ _).sepConj ((V.noro _ _).sepConj ((kwalkCells_noRO _ _ _).sepConj (SepProp.NoRO.memRegion _ _))))

/-! ## The statement -/

def Later {V : Tables2} (x : TaArgs V) (t : MachineData) (y : TaArgs V) (s : MachineData) : Prop :=
  (∃ (st' : Store) (img' : StoreImg2) (vi' : V.Img) (c : NumSt), y = { x with st := st', img := img', vi := vi', nst := c } ∧ Grow2 x.img img' ∧
    AbsLeft x.p.memberNames x.lvls (IbList.hs x.hv) t.regs.rdi.toBitVec.toNat x.st st') ∧
    s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.rcx = t.regs.rcx

abbrev TaOut (V : Tables2) (dm : Nat) (x : TaArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  OutcomeW (taC V dm) (Again (taC V dm) 0 Later (Kraken.Labels.label! "ib_target_abs_b")) 0 x R ra t st

/-! ## The cuts of `ib_target_abs` -/

inductive TaCut (V : Tables2) | entry | run (c : NumSt) | full (st' : Store) (img' : StoreImg2) (vi' : V.Img) (c : NumSt) (e : BitVec 32)

/-- The entry's facts, at every cut. -/
def TaFacts (V : Tables2) (dm : Nat) (x : TaArgs V) (t : MachineData) : Prop :=
  t.df = false ∧ (taC V dm).args x t ∧ (taC V dm).acc x t ∧ StackOK 0 t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8

def TaLeft {V : Tables2} (x : TaArgs V) (t : MachineData) (st' : Store) (img' : StoreImg2) (vi' : V.Img) (c : NumSt) : Prop :=
  StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧ NumOK c ∧
    AbsLeft x.p.memberNames x.lvls (IbList.hs x.hv) t.regs.rdi.toBitVec.toNat x.st st'

def ctxAt {V : Tables2} (x : TaArgs V) (sp : BitVec 64) : SepProp := sp ↦₆₄* ctxWords (shMembers x.hdr) x.p.k x.lvls x.hl x.hv.length

def DoorMem {V : Tables2} (x : TaArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (img' : StoreImg2) (vi' : V.Img) (c : NumSt) (W : SepProp) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Frame t (t.regs.rsp.toBitVec - 120#64) ∗ W ∗ ctxAt x (t.regs.rsp.toBitVec - 120#64) ∗
    memRegion x.lo ((t.regs.rsp.toBitVec - 120#64).toNat - x.lo.toNat) ∗ StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
    KWalkCells t.regs.r14.toBitVec x.lim c ∗ memRegion (t.regs.r14.toBitVec + 3920#64) 8 ∗ ShapeCells x.a x.hdr x.msw x.hl x.hv ∗ R

def taCuts {V : Tables2} (dm : Nat) (x : TaArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (TaCut V) where
  lab
    | .entry => "ib_target_abs__door"
    | .run _ => "ib_target_abs__run"
    | .full .. => "ib_target_abs__full"
  pre
    | .entry => fun s => s = t ∧ TaFacts V dm x t
    | .run c => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120#64 ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ TaFacts V dm x t ∧
        AbsM x.p.memberNames x.lvls (IbList.hs x.hv) x.st c.num c
    | .full st' img' vi' c _ => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ TaFacts V dm x t ∧
        TaLeft x t st' img' vi' c
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((taC V dm).pre x t.noMem ∗ R))
    | .run c => fun _ => SepProp.Satisfies (DoorMem x R ra t x.img x.vi c (memRegion (t.regs.rsp.toBitVec - 80#64) 8))
    | .full _ img' vi' c e => fun _ => SepProp.Satisfies (DoorMem x R ra t img' vi' c (((t.regs.rsp.toBitVec - 80#64) ↦₃₂ e) ∗ memRegion (t.regs.rsp.toBitVec - 76#64) 4))
  meas
    | .entry => fun _ => 2
    | .run _ => fun _ => 1
    | .full .. => fun _ => 0

/-! ## The ends -/

theorem ta_end {V : Tables2} {dm : Nat} {x : TaArgs V} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64} (h : GiveUpAt t a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    TaOut V dm x R ra t ⟨st, a⟩ := Or.inl (Or.inr ⟨h, hm⟩)

theorem ta_ret {V : Tables2} {dm : Nat} {x : TaArgs V} {R : SepProp} {ra : Int64} {t st : MachineData} (st' : Store) (img' : StoreImg2) (vi' : V.Img) (c' : NumSt) (e : BitVec 32)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t st)
    (hφ : taw x.p.memberNames x.lvls (IbList.hs x.hv) t.regs.rdi.toBitVec.toNat x.st = some (st.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧ NumOK c')
    (hres : st.regs.rax.toBitVec.toNat < 2 ^ 32) (hroom : x.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat)
    (hm : st.dmem ⊨ DoorMem x R ra t img' vi' c' (((t.regs.rsp.toBitVec - 80#64) ↦₃₂ e) ∗ memRegion (t.regs.rsp.toBitVec - 76#64) 4)) : TaOut V dm x R ra t ⟨st, ra⟩ := by
  refine Or.inl (Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, Kept.intro, hres⟩)
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  have h1 : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗ KWalkCells t.regs.r14.toBitVec x.lim c' ∗
      memRegion (t.regs.r14.toBitVec + 3920#64) 8 ∗ ShapeCells x.a x.hdr x.msw x.hl x.hv ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) := by
    refine Satisfies.mono (entails_trans (Entails.of_eq ?_) (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (door_area t x.lo t.regs.rsp.toBitVec hroom e (shMembers x.hdr) (BitVec.ofNat 64 x.p.k) (BitVec.ofNat 64 x.lvls) x.hl (BitVec.ofNat 64 x.hv.length)))))))))) hm
    unfold DoorMem ctxAt ctxWords
    rw [fr_addr t.regs.rsp.toBitVec 80 40 rfl, fr_addr t.regs.rsp.toBitVec 76 44 rfl]
    ac_rfl
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left ?_)) h1
  exact fun h hp => ⟨st', img', vi', c', (pure_intro hφ) h hp⟩

/-! ## The regions -/

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) {V : Tables2} {dm : Nat} (hclr : bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear"))
    (x : TaArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : (taCuts dm x R ra t).Region (TaOut V dm x R ra t) .entry := by
  xenter hk
  obtain ⟨hst, hF⟩ := hpre
  subst hst
  obtain ⟨hdf, hargs, hacc, hstk, hal⟩ := id hF
  obtain ⟨hsia, hdxa, hcxa, himg, hvok, h32, hve, hshape, hhvl, hholes, hno, hslack, hroom⟩ := id hargs
  simp only [taRoom] at hroom
  obtain ⟨hsacc, hvacc, ⟨hwN, hwG, hwK⟩, hRa, hRms, hRhl, hSA⟩ := id hacc
  obtain ⟨hhdrl, hshK, hshL, hmsn⟩ := id hshape
  have hrlt := s.regs.rsp.toBitVec.isLt
  have h3640 : X86WP.WrOK (s.regs.r14.toBitVec + 3640#64) 4 := hsacc.1.sub 3640 4 (by lia)
  have h3640r : X86WP.RdOK (s.regs.r14.toBitVec + 3640#64) 4 := X86WP.RdOK.of_wr h3640
  have hsh : 6 < x.hdr.length := by rw [hhdrl]; decide
  have hRa' : X86WP.RdOK s.regs.rsi.toBitVec 72 := by
    rw [show s.regs.rsi.toBitVec = x.a from hsia, show (72 : Nat) = 8 * x.hdr.length from by rw [hhdrl]; rfl]; exact hRa
  have hS128 : StackAt 128 s.regs.rsp.toBitVec := hSA.guard (by lia)
  have hwr : ∀ j : Nat, 8 ≤ j → j ≤ 128 → WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 j) 8 := fun j h1 h2 =>
    StackOK.wr (t := s) hS128 (by lia) (j := j) (n := 8) (by lia) (by lia)
  have hw8 := hwr 8 (by decide) (by decide)
  have hw16 := hwr 16 (by decide) (by decide)
  have hw24 := hwr 24 (by decide) (by decide)
  have hw32 := hwr 32 (by decide) (by decide)
  have hw40 := hwr 40 (by decide) (by decide)
  have hw48 := hwr 48 (by decide) (by decide)
  have hw56 := hwr 56 (by decide) (by decide)
  have hw64 := hwr 64 (by decide) (by decide)
  have hw88 := hwr 88 (by decide) (by decide)
  have hw96 := hwr 96 (by decide) (by decide)
  have hw104 := hwr 104 (by decide) (by decide)
  have hw112 := hwr 112 (by decide) (by decide)
  have hw120 := hwr 120 (by decide) (by decide)
  have ek : BitVec.setWidth 64 (BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 0)) = BitVec.ofNat 64 x.p.k := by
    have hv : (lo32 x.hdr 0).toNat = x.p.k := hshK
    simp only [lo32, BitVec.toNat_setWidth] at hv
    have hlt := (x.hdr.getD 0 0#64).isLt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
    lia
  have el : BitVec.setWidth 64 (BitVec.setWidth 32 (x.hdr.getD 3 0#64 >>> 32)) = BitVec.ofNat 64 x.lvls := by
    have hv : (hi32 x.hdr 3).toNat = x.lvls := hshL
    simp only [hi32, BitVec.toNat_setWidth] at hv
    have hlt := (x.hdr.getD 3 0#64 >>> 32).isLt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    lia
  have ec : s.regs.rcx.toBitVec = BitVec.ofNat 64 x.hv.length := by
    have h1 : s.regs.rcx.toBitVec.toNat = x.hv.length := hcxa
    have hlt := s.regs.rcx.toBitVec.isLt
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, h1]
    lia
  have ed : s.regs.rdx.toBitVec = x.hl := hdxa
  have esi : x.a = s.regs.rsi.toBitVec := hsia.symm
  have e120 : (s.regs.rsp.toBitVec - 120#64).toNat = s.regs.rsp.toBitVec.toNat - 120 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  obtain ⟨Z, hZ⟩ : ∃ Z : SepProp, ∀ n, NumCells s.regs.r14.toBitVec { x.nst with num := n } = ((s.regs.r14.toBitVec + 3640#64) ↦₃₂ numW n) ∗ Z :=
    ⟨((s.regs.r14.toBitVec + 3644#64) ↦₃₂ numW x.nst.old) ∗ ((s.regs.r14.toBitVec + 3648#64) ↦₆₄ ConLecheX86.Hand.Kept.wnStep) ∗ ((s.regs.r14.toBitVec + ConLecheX86.F2.Prove.Walk.Wn.oWn) ↦₆₄* x.nst.wn) ∗
      ConLecheX86.Hand.Kept.WkTab.WkCells s.regs.r14.toBitVec x.nst.wk, fun _ => rfl⟩
  have hZ0 : NumCells s.regs.r14.toBitVec x.nst = ((s.regs.r14.toBitVec + 3640#64) ↦₃₂ numW x.nst.num) ∗ Z := hZ x.nst.num
  rw [show (taC V dm).pre x s.noMem = (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗ KWalkCells s.regs.r14.toBitVec x.lim x.nst ∗
    memRegion (s.regs.r14.toBitVec + 3920#64) 8 ∗ ShapeCells x.a x.hdr x.msw x.hl x.hv ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) from rfl]
  simp only [ShapeCells, KWalkCells, hZ0]
  rw [esi, area_door x.lo s.regs.rsp.toBitVec (by lia)]
  xrun hk
  ·
    have hnc : x.nst.num + 1 < 2 ^ 16 := raise_lt hno.num (by assumption)
    xcut (.run { x.nst with num := x.nst.num + 1 })
    · exact ⟨by first | rfl | xnormt, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, hF, Memo.start hno hnc fun k r h => Says.oldP (Nat.le_add_left _ _) hnc (Nat.lt_succ_self _) k r h⟩
    · rw [numW_step, ek, el, ec, ed] at hm
      simp only [DoorMem, ctxAt, ctxWords, KWalkCells, ShapeCells]
      rw [frame_r, ctx_r, hZ, esi]
      rw [ec, ed]
      xsep hm
  ·
    have hc : ¬ x.nst.num + 1 < 2 ^ 16 := raise_ge hno.num (by assumption)
    rw [numW_turn hno.num hc, ek, el, ec, ed, area_turn x.lo s.regs.rsp.toBitVec (by lia)]
    xcallHe hclr with ({ x.nst with num := 0 } : NumSt) (frame := Fw)
    case Fw =>
      exact (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Frame s (s.regs.rsp.toBitVec - 120#64) ∗ memRegion (s.regs.rsp.toBitVec - 80#64) 8 ∗ ctxAt x (s.regs.rsp.toBitVec - 120#64) ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 192#64).toNat - x.lo.toNat) ∗ StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗
        ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ memRegion (s.regs.r14.toBitVec + 3920#64) 8 ∗ (s.regs.rsi.toBitVec ↦₆₄ᵣ* x.hdr) ∗ (shMembers x.hdr ↦₆₄ᵣ* x.msw) ∗ (x.hl ↦₃₂ᵣ* x.hv) ∗ R
    case hd => decide
    case hmem =>
      simp only [bwClearC, ctxAt, ctxWords, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [show s.regs.rsp.toBitVec - 120#64 - 8 = s.regs.rsp.toBitVec - 128#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 128#64 - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 192#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), frame_r, ctx_r, hZ, ec, ed]
      xent
    case hal => xnormt; rw [e120]; lia
    case hdf => xn hdf
    case hargs => exact ⟨hno.len, hwG⟩
    case hacc => exact ⟨hsacc.1, hwN⟩
    case hstk =>
      simp only [Reg64s.get64]
      have hb : StackArea x.lo (s.regs.rsp.toBitVec - 120#64 - BitVec.ofNat 64 8) := by
        rw [show s.regs.rsp.toBitVec - 120#64 - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 128 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact hSA.below (n := 128) (by lia)
      refine hb.guard (slack := 64) ?_
      have e : (s.regs.rsp.toBitVec - 120#64 - BitVec.ofNat 64 8).toNat = s.regs.rsp.toBitVec.toNat - 128 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
      rw [e]; lia
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨rfl, h14', h15', hdf', -⟩ := hends
      have hg : GiveUpAt s.noMem (Kraken.Labels.label! "cl_exhausted") s'.noMem := ⟨GiveUp.exhausted, h14', h15', hdf', Kept.intro⟩
      repeat (first
        | exact Runs.done (Or.inl (ta_end hg hm'))
        | replace hm' := any_absorb' hm')
    case hret =>
      intro s' _
      simp only [bwClearC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine wpS_pure1 fun hφ => ?_
      obtain ⟨-, -, -, hdi', -, -, -, htn⟩ := hφ
      rw [show s.regs.rsp.toBitVec - 120#64 - 8 = s.regs.rsp.toBitVec - 128#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 128#64 - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 192#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show ({ x.nst with num := 0 } : NumSt).cleared = x.nst.cleared from rfl]
      xrun hk
      simp only [afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hdi'
      xcut (.run x.nst.cleared)
      · exact ⟨by first | rfl | xnormt, hdi', ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, hF, Memo.cleared hno.wk htn fun k r h => Says.oldP (Nat.le_refl _) (by decide) (Nat.lt_succ_self _) k r h⟩
      · simp only [DoorMem, KWalkCells, ShapeCells]
        rw [esi, area_turn x.lo s.regs.rsp.toBitVec (by lia)]
        xsep hm

set_option maxHeartbeats 4000000 in
theorem r_run {k kl : Nat} (hk : XInfixAt code k) (hleaf : XInfixAt leafCode kl) {V : Tables2} {dm : Nat} (hgo : MeetsW (goC V dm) AbsFull 0 (Kraken.Labels.label! "ib_target_abs_go"))
    (x : TaArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) : (taCuts dm x R ra t).Region (TaOut V dm x R ra t) (.run c) := by
  xenter hk
  obtain ⟨hsp, hrdi, hsaved, hdf, hF, hmemo⟩ := hpre
  obtain ⟨hdft, hargs, hacc, hstk, hal⟩ := id hF
  obtain ⟨hsi, hdx, hcx, himg, hvok, h32, hve, hshape, hhvl, hholes, hno, hslack, hroom⟩ := id hargs
  simp only [taRoom] at hroom
  obtain ⟨hsacc, hvacc, hnum, hRa, hRms, hRhl, hSA⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hhdrl, hshK, hshL, hmsn⟩ := id hshape
  have hrlt := t.regs.rsp.toBitVec.isLt
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 120#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  have h80 : t.regs.rsp.toBitVec - 80#64 = s.regs.rsp.toBitVec + 40#64 := by rw [hsp, fr_addr _ 80 40 rfl]
  have h76 : t.regs.rsp.toBitVec - 76#64 = s.regs.rsp.toBitVec + 44#64 := by rw [hsp, fr_addr _ 76 44 rfl]
  have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 120 := by rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsp8n : (s.regs.rsp.toBitVec - 8#64).toNat = t.regs.rsp.toBitVec.toNat - 128 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hk32 : x.p.k < 2 ^ 32 := by rw [← hshK]; exact (lo32 x.hdr 0).isLt
  have hl32 : x.lvls < 2 ^ 32 := by rw [← hshL]; exact (hi32 x.hdr 3).isLt
  have hS120 : StackAt 120 t.regs.rsp.toBitVec := hSA.guard (by lia)
  have hSAs : StackArea x.lo s.regs.rsp.toBitVec := by rw [hsp]; exact hSA.below (n := 120) (by lia)
  have hwF : WrOK s.regs.rsp.toBitVec 128 := by rw [hsp]; exact hS120.2
  have hrF : RdOK s.regs.rsp.toBitVec 128 := RdOK.of_wr hwF
  have hrdict : RdOK s.regs.rsp.toBitVec 40 := hrF.within (by rw [BitVec.sub_self]; decide)
  have hw40 : WrOK (s.regs.rsp.toBitVec + 40#64) 4 := hwF.sub 40 4 (by decide)
  have hr40 : RdOK (s.regs.rsp.toBitVec + 40#64) 4 := RdOK.of_wr hw40
  have hr88 : RdOK (s.regs.rsp.toBitVec + 88#64) 8 := RdOK.of_wr (hwF.sub 88 8 (by decide))
  have hr96 : RdOK (s.regs.rsp.toBitVec + 96#64) 8 := RdOK.of_wr (hwF.sub 96 8 (by decide))
  have hr104 : RdOK (s.regs.rsp.toBitVec + 104#64) 8 := RdOK.of_wr (hwF.sub 104 8 (by decide))
  have hr112 : RdOK (s.regs.rsp.toBitVec + 112#64) 8 := RdOK.of_wr (hwF.sub 112 8 (by decide))
  have hr120 : RdOK (s.regs.rsp.toBitVec + 120#64) 8 := RdOK.of_wr (hwF.sub 120 8 (by decide))
  have hwS4 : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsacc.1
  have h20x : WrOK (s.regs.r14.toBitVec + 3920#64) 8 := hwS4.sub 3920 8 (by decide)
  have hR20 : RdOK (s.regs.r14.toBitVec + 3920#64) 8 := RdOK.of_wr h20x
  have hwE : WrOK (s.regs.r14.toBitVec + 3908#64) 4 := hwS4.sub 3908 4 (by decide)
  have hrE : RdOK (s.regs.r14.toBitVec + 3908#64) 4 := RdOK.of_wr hwE
  obtain ⟨Z, eZ, eW⟩ := numCells_ents s.regs.r14.toBitVec c
  simp only [DoorMem, ctxAt, ShapeCells, KWalkCells, Frame]
  rw [← hsp, h80, ht, ← h14, ← h15, eZ, word_two, area_step_sp x.lo s.regs.rsp.toBitVec (by lia)]
  xrun hk
  refine wpS_callDoor (D := 8) ?htgt (goLend_meetsW hgo) (x := goY x s.regs.rsp.toBitVec (setEnts c 0#32))
    (W := goOwn (goY x s.regs.rsp.toBitVec (setEnts c 0#32)) ∗
      goLeft (goY x s.regs.rsp.toBitVec (setEnts c 0#32)) s.regs.r15.toBitVec s.regs.r14.toBitVec (s.regs.rsp.toBitVec - 8#64) s.regs.rdi.toBitVec.toNat)
    (F := ((s.regs.rsp.toBitVec + 120#64) ↦₆₄ ra.toBitVec) ∗ Frame t s.regs.rsp.toBitVec ∗ ((s.regs.rsp.toBitVec + 40#64) ↦₃₂ c.wk.ents) ∗ memRegion (s.regs.rsp.toBitVec + 44#64) 4 ∗
      (x.a ↦₆₄ᵣ* x.hdr) ∗ R) (by decide) (by decide) hleaf ?hX h20x ?hmem ?hal ?hdf ?hargs ?hret ?hback ?hend ?hacc ?hstk
  case htgt => xtgt
  case hX =>
    rintro R' ra' t' st ⟨m', ra2, rfl⟩ ⟨⟨h1, h2, h3, h4⟩, hw⟩
    refine ⟨h1, h2, h3, h4, ?_⟩
    simp only [callEntry, Reg64s.get64, Reg64s.set64] at hw ⊢
    refine Satisfies.mono (Entails.of_eq ?_) hw
    show _ = _ ∗ (_ ∗ ((goOwn _ ∗ goLeft _ _ _ (s.regs.rsp.toBitVec - 8) _) ∗ _))
    ac_rfl
  case hmem =>
    simp only [goLendC, lendC, goOwn, goRest, goY, KWalkCells, Frame, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [eW]
    xent
  case hal => xnormt; rw [hspn]; lia
  case hdf => xn hdf
  case hargs =>
    simp only [goLendC, lendC, goC, goY, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.names, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.holes, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨trivial, himg, hvok, ?_, ?_, hmsn, hk32, hl32, hhvl, hholes, ⟨setEnts_ok hmemo.ok _, hmemo.num, hmemo.pos, hmemo.first, hmemo.second⟩,
      by show (0 : Nat) < ConLecheX86.F2.Prove.Walk.Wn.wnSlots; decide, hslack⟩
    · rw [hrdi]; exact h32
    · rw [hrdi]; exact hve
  case hacc =>
    simp only [goLendC, lendC, goC, goY, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14, h15]
    exact ⟨hsacc, hvacc, hnum, hrdict, hRms, hRhl, hSAs.below (n := 8) (by rw [hspn]; lia)⟩
  case hstk =>
    simp only [Reg64s.get64]
    exact (hSAs.below (n := 8) (by rw [hspn]; lia)).guard (by
      have : (s.regs.rsp.toBitVec - BitVec.ofNat 64 8).toNat = t.regs.rsp.toBitVec.toNat - 128 := hsp8n
      rw [this]; lia)
  case hend =>
    intro ra' a' s'' hends hm'
    have hg := GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15) Kept.intro
    refine Runs.done (Or.inl (ta_end hg ?_))
    repeat (first | exact hm' | replace hm' := any_absorb' hm')
  case hret =>
    intro s'' hres
    refine wpS_openL4 (fun st' img' vi' c' hφ => ?_)
    simp only [goOwn, goY, KWalkCells, Frame, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    have hres' : s''.regs.rax.toBitVec.toNat < 2 ^ 32 := by
      have h := hres; simp only [goLendC, lendC, goC, goY] at h; xnorm_at h; exact h
    obtain ⟨Z', eZ', eW'⟩ := numCells_ents s.regs.r14.toBitVec c'
    rw [eZ']
    xstep 2
    ·
      exfalso
      rename_i hz
      have h0 : s.regs.rsp.toBitVec - 8#64 = 0#64 := by simpa using hz
      rw [h0] at hsp8n
      have h1 : (0#64 : BitVec 64).toNat = 0 := rfl
      lia
    xrun hk
    xend
    refine ta_ret st' img' vi' (setEnts c' c.wk.ents) c.wk.ents ?_ rfl ?_ ?_ (by xnormt; exact hres') (by lia) ?_
    · show s.regs.rsp.toBitVec + 128#64 = t.regs.rsp.toBitVec + 8#64
      rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · exact ⟨rfl, rfl, rfl, rfl, h14, h15⟩
    · refine ⟨?_, hφ.2.1, hφ.2.2.1, ?_, hφ.2.2.2.2.1, setEnts_ok hφ.2.2.2.2.2.1.ok _⟩
      · have h1 := hφ.1
        xnorm_at h1
        xnormt
        rw [← hrdi]
        exact h1
      · have h2 := hφ.2.2.2.1
        xnorm_at h2
        rw [← h14]
        exact h2
    · simp only [DoorMem, ctxAt, ShapeCells, KWalkCells, Frame]
      rw [← hsp, h80, h76, ht, ← h14, ← h15, eW', area_step_sp x.lo s.regs.rsp.toBitVec (by lia)]
      xsep hm
  case hback =>
    intro s'' b1 b2 b3 b4
    refine wpS_openL4 (fun st' img' vi' c' hφ => ?_)
    obtain ⟨hleft, hok', hvok', hvacc', hgr', hafter⟩ := hφ
    have hsp2 : s''.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [b1]
    have g14 : s''.regs.r14 = s.regs.r14 := b2
    have g15 : s''.regs.r15 = s.regs.r15 := b3
    have hR20' : RdOK (s''.regs.r14.toBitVec + 3920#64) 8 := by rw [g14]; exact hR20
    simp only [goOwn, goY, Reg64s.get64]
    rw [← g14]
    xstep 2
    xcut (.full st' img' vi' c' c.wk.ents)
    · exact ⟨by rw [hsp2, hsp], g14.trans h14, g15.trans h15, b4, hF, hok', hvok', by rw [← h14]; exact hvacc', hgr', hafter.1.ok, by rw [← hrdi]; exact hleft⟩
    · simp only [DoorMem, ctxAt, ShapeCells]
      rw [← hsp, h80, h76, ht, ← h14, ← h15, ← g14, area_step_sp x.lo s.regs.rsp.toBitVec (by lia)]
      xsep hm

set_option maxHeartbeats 4000000 in
theorem r_full {k : Nat} (hk : XInfixAt code k) {V : Tables2} {dm : Nat} (x : TaArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (st' : Store) (img' : StoreImg2) (vi' : V.Img) (c : NumSt) (e : BitVec 32) :
    (taCuts dm x R ra t).Region (TaOut V dm x R ra t) (.full st' img' vi' c e) := by
  xenter hk
  obtain ⟨hsp, h14, h15, hdf, hF, hok', hvok', hvacc', hgr', hno', hleft⟩ := hpre
  obtain ⟨hdft, hargs, hacc, hstk, hal⟩ := id hF
  obtain ⟨hsi, hdx, hcx, himg, hvok, h32, hve, hshape, hhvl, hholes, hno, hslack, hroom⟩ := id hargs
  simp only [taRoom] at hroom
  obtain ⟨hsacc, hvacc, hnum, hRa, hRms, hRhl, hSA⟩ := id hacc
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 120#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  have h80 : t.regs.rsp.toBitVec - 80#64 = s.regs.rsp.toBitVec + 40#64 := by rw [hsp, fr_addr _ 80 40 rfl]
  have h76 : t.regs.rsp.toBitVec - 76#64 = s.regs.rsp.toBitVec + 44#64 := by rw [hsp, fr_addr _ 76 44 rfl]
  have hS120 : StackAt 120 t.regs.rsp.toBitVec := hSA.guard (by lia)
  have hrF : RdOK s.regs.rsp.toBitVec 128 := by rw [hsp]; exact hS120.1
  have hrd : ∀ b n : Nat, b + n ≤ 128 → RdOK (s.regs.rsp.toBitVec + BitVec.ofNat 64 b) n := fun b n h => hrF.sub b n h
  have hr40 := hrd 40 4 (by decide)
  have hr56 := hrd 56 8 (by decide)
  have hr64 := hrd 64 8 (by decide)
  have hr72 := hrd 72 8 (by decide)
  have hr80 := hrd 80 8 (by decide)
  have hr88 := hrd 88 8 (by decide)
  have hr96 := hrd 96 8 (by decide)
  have hr104 := hrd 104 8 (by decide)
  have hr112 := hrd 112 8 (by decide)
  have hwS4 : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsacc.1
  have h96x : WrOK (s.regs.r14.toBitVec + 96#64) 8 := hwS4.sub 96 8 (by decide)
  have hR96 : RdOK (s.regs.r14.toBitVec + 96#64) 8 := RdOK.of_wr h96x
  have h08 : WrOK (s.regs.r14.toBitVec + 3908#64) 4 := hwS4.sub 3908 4 (by decide)
  obtain ⟨Z, eZ, eZ'⟩ := numCells_two s.regs.r14.toBitVec c
  simp only [DoorMem, KWalkCells, Frame]
  rw [← hsp, h80, h76, ht, ← h14, ← h15, eZ]
  xrun hk
  refine again_exit (c := taC V dm) (y := { x with st := st', img := img', vi := vi', nst := setMark (setEnts c e) (c.wk.mark - 1#64) }) (fun st h => Or.inl (Or.inr h))
    (fun _ => ⟨⟨st', img', vi', _, rfl, hgr', hleft⟩, rfl, rfl, rfl, rfl⟩) (by xnormt; rw [ht]) ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hal hdf
    ⟨hsi, hdx, hcx, hok', hvok', h32, ConLecheX86.Prove.Walk.isSome_ext hleft.ext hve, hshape, hhvl, fun a ha => ConLecheX86.Prove.Walk.isSome_ext hleft.ext (hholes a ha),
      setMark_ok (setEnts_ok hno' _) _, hslack, ?_⟩ ?_ hstk ?_
  · xnormt; rw [← ht]; exact hroom
  · show StoreAcc2 _ _ _ ∧ V.acc _ _ ∧ NumAcc _ ∧ RdOK _ _ ∧ RdOK _ _ ∧ RdOK _ _ ∧ StackArea _ _
    xnormt
    rw [h15, h14, ← ht]
    exact ⟨StoreAcc2.of_geom hsacc hgr'.len hgr'.tabs hgr'.keep, hvacc', hnum, hRa, hRms, hRhl, hSA⟩
  · simp only [taC, KWalkCells, MachineData.noMem]
    xnormt
    rw [ht, eZ']
    refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (door_area_sp t x.lo s.regs.rsp.toBitVec (by rw [← ht]; lia) e (shMembers x.hdr) (BitVec.ofNat 64 x.p.k) (BitVec.ofNat 64 x.lvls) x.hl (BitVec.ofNat 64 x.hv.length)))))))))
    unfold ctxAt ctxWords Frame
    xent

/-! ## The top -/

theorem ta_door_code {k kl : Nat} (hk : XInfixAt code k) (hleaf : XInfixAt leafCode kl) {V : Tables2} {dm : Nat} (hclr : bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear"))
    (hgo : MeetsW (goC V dm) AbsFull 0 (Kraken.Labels.label! "ib_target_abs_go")) :
    MeetsW (taC V dm) (Again (taC V dm) 0 Later (Kraken.Labels.label! "ib_target_abs_b")) 0 (Kraken.Labels.label! "ib_target_abs__door") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (taCuts dm x R ra t).runs_label (fun
    | .entry => r_entry hk hclr x R ra t
    | .run c => r_run hk hleaf hgo x R ra t c
    | .full st' img' vi' c e => r_full hk x R ra t st' img' vi' c e)
    .entry rfl ⟨rfl, hdf, hargs, hacc, hstk, hal⟩ hmem

end Ta152

end ConLecheX86.F2.Prove.F11.TargetAbs
