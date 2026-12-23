module

public import X86WP.Rules.Int
public import X86WP.Mech.Rules
public import X86WP.Heap.Bridge

open Kraken.X64

@[expose] public section

open Std Std.ExtHashMap
open Kraken.Stack (Owned Reserve)
open X86WP.Mech

namespace X86WP

/-- The state after a call from `s` returned in `s'`: `s'` with the registers that the System V
convention keeps set to the caller's values (on upstream Kraken `Kept` names no field of the state). -/
def afterCall (s s' : MachineData) : MachineData :=
  { s' with
    regs := { s'.regs with rbx := s.regs.rbx, rsp := s.regs.rsp, rbp := s.regs.rbp,
                           r12 := s.regs.r12, r13 := s.regs.r13, r14 := s.regs.r14, r15 := s.regs.r15 }
    df := false }

theorem afterCall_eq {s s' : MachineData} {ra : Int64} {d : Nat} {R : DataMem → Prop}
    (h : Kraken.X64.SysV.Ret d R ra (callEntry s ra) s') (hK : Kept (callEntry s ra) s') :
    { afterCall s s' with dmem := s'.dmem } = s' := by
  obtain ⟨hrsp, hdf, ⟨hbx, hbp, h12, h13, h14, h15⟩, -⟩ := h
  have hrsp' : s'.regs.rsp = s.regs.rsp := by
    apply UInt64.toBitVec_inj.mp
    rw [hrsp]
    simp [callEntry, Reg64s.set64, Reg64s.get64, BitVec.sub_add_cancel]
  cases s' with
  | mk regs zmms status df dmem =>
    cases regs
    simp only [callEntry, Reg64s.set64] at hbx hbp h12 h13 h14 h15 hdf hrsp'
    simp only [afterCall, hbx, hbp, h12, h13, h14, h15, hdf, hrsp']

variable [XHost] {α : Type}

/-! ## Targets, for every memory of the assertion and every instruction range -/

theorem tgt_label {aw : Width} {s : MachineData} {M : DataMem → Prop} {l : String} :
    ∀ m, M m → ∀ pr, @TargetIs _ (.mk aw) (.rel (.sub (.label l) .after_current_instruction))
      { s with dmem := m } pr (Kraken.Labels.label! l).toBitVec := by
  intro m _ pr ret P h
  simp only [RelRegOrMem.interp, ConstExpr.interp!, Int64.add_sub_cancel_left]
  exact h

theorem tgt_reg64 {aw : Width} {s : MachineData} {M : DataMem → Prop} {r : Reg64} :
    ∀ m, M m → ∀ pr, @TargetIs _ (.mk aw) (.reg (.low r .W64)) { s with dmem := m } pr
      (s.regs.get64 r) := by
  intro m _ pr ret P h
  simp only [RelRegOrMem.interp]
  rw [get_low64]; exact h

/-- Through a memory cell (a GOT cell, a table slot): 64-bit address size. -/
theorem tgt_mem {s : MachineData} {M : DataMem → Prop} {a : AddrExpr} {ea v : BitVec 64}
    (ha : AddrEq s.regs a ea) (hM : MemRd M ea .W64 v) (hr : RdOK ea 8) :
    ∀ m, M m → ∀ pr, @TargetIs _ (.mk .W64) (.mem a) { s with dmem := m } pr v := by
  intro m hm pr ret P h
  simp only [RelRegOrMem.interp]
  have hea : (@AddrExpr.interp _ ⟨.W64⟩ a ({ s with dmem := m } : MachineData).regs pr).zeroExtend 64
      = ea := ha pr
  rw [hea]
  obtain ⟨i, hi, hv⟩ := hM m hm
  unfold MachineData.load
  refine Kraken.Effects.AllC_require_read (Width.bytes_lt _) hr ?_
  simp only [hi]
  rw [hv]; exact h

/-- **A call to a contract, in stepping form.** As `wpS_call_meets`; after the return the block goes
on from `afterCall s s'` for every returned state `s'` with the contract's results. -/
theorem wpS_call {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {M : DataMem → Prop} {a : BitVec 64}
    (htgt : ∀ m, M m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr a)
    {c : Contract α} {d : Nat} (hc : c.Meets d (Int64.ofBitVec a)) {x : α} {F : X86WP.Heap.SepProp}
    (hmem : ∀ m, M m → ∀ ra : Int64, (Owned 8 (s.regs.get64 .rsp - 8) ⋆
      (Reserve d (s.regs.get64 .rsp - 8) ⋆
        X86WP.Heap.SepProp.Satisfies (c.pre x (callEntry s ra).noMem ∗ F))) m)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hargs : ∀ ra : Int64, c.args x (callEntry s ra).noMem)
    (hret : ∀ (ra : Int64) (s' : MachineData),
      c.res x (callEntry s ra).noMem (afterCall s s').noMem →
      wpS rest Q E (afterCall s s')
        (Owned 8 (s.regs.get64 .rsp - 8) ⋆ (Reserve d (s.regs.get64 .rsp - 8) ⋆
          X86WP.Heap.SepProp.Satisfies (c.post x (callEntry s ra).noMem (afterCall s s').noMem ∗ F))))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), c.ends x (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ X86WP.Heap.SepProp.anyHeap ∗ F) → E a' s')
    (hacc : ∀ ra : Int64, c.acc x (callEntry s ra).noMem) (hstk : StackAt d (s.regs.get64 .rsp - 8)) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s M := by
  refine wpS_call_meets htgt hc hmem hal hdf hargs hacc hstk ?_ hend
  intro ra s' hR hK hres
  have he := afterCall_eq hR hK
  have hnm : (afterCall s s').noMem = s'.noMem := by
    conv => rhs; rw [← he]
  rw [← hnm] at hres
  have hw := hret ra s' hres
  obtain ⟨-, -, -, hm⟩ := hR
  have hm' : (Owned 8 (s.regs.get64 .rsp - 8) ⋆ (Reserve d (s.regs.get64 .rsp - 8) ⋆
      X86WP.Heap.SepProp.Satisfies (c.post x (callEntry s ra).noMem (afterCall s s').noMem ∗ F))) s'.dmem := by
    rw [hnm]
    have : (callEntry s ra).regs.rsp.toBitVec = s.regs.get64 .rsp - 8 := by
      simp [callEntry, Reg64s.set64, Reg64s.get64]
    rw [this] at hm
    exact hm
  have := hw s'.dmem hm'
  rw [he] at this
  exact this

/-- **A call to a contract, in stepping form, over the heap layer** (`M = SepProp.Satisfies P`): the
return slot and the callee's stack grant are regions of the caller's assertion just below the stack
pointer; after the return they come back as regions beside the callee's `post`. -/
theorem wpS_callH {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P : X86WP.Heap.SepProp} {a : BitVec 64}
    (htgt : ∀ m, X86WP.Heap.SepProp.Satisfies P m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr a)
    {c : Contract α} {d : Nat} (hc : c.Meets d (Int64.ofBitVec a)) {x : α} {F : X86WP.Heap.SepProp}
    (hd : d ≤ 2 ^ 64)
    (hmem : X86WP.Heap.SepProp.Entails P
      (X86WP.Heap.SepProp.sepConj (X86WP.Heap.memRegion (s.regs.get64 .rsp - 8) 8)
        (X86WP.Heap.SepProp.sepConj
          (X86WP.Heap.memRegion (s.regs.get64 .rsp - 8 - BitVec.ofNat 64 d) d)
          (X86WP.Heap.SepProp.sepConj (c.pre x (callEntry s 0).noMem) F))))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hargs : c.args x (callEntry s 0).noMem)
    (hret : ∀ s' : MachineData, c.res x (callEntry s 0).noMem (afterCall s s').noMem →
      wpS rest Q E (afterCall s s') (X86WP.Heap.SepProp.Satisfies
        (X86WP.Heap.SepProp.sepConj (X86WP.Heap.memRegion (s.regs.get64 .rsp - 8) 8)
          (X86WP.Heap.SepProp.sepConj
            (X86WP.Heap.memRegion (s.regs.get64 .rsp - 8 - BitVec.ofNat 64 d) d)
            (X86WP.Heap.SepProp.sepConj (c.post x (callEntry s 0).noMem (afterCall s s').noMem) F)))))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), c.ends x (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ X86WP.Heap.SepProp.anyHeap ∗ F) → E a' s')
    (hacc : c.acc x (callEntry s 0).noMem) (hstk : StackAt d (s.regs.get64 .rsp - 8)) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (X86WP.Heap.SepProp.Satisfies P) := by
  refine wpS_call htgt hc ?_ hal hdf (fun _ => hargs) ?_ hend (fun _ => hacc) hstk
  · intro m hm ra
    exact X86WP.Heap.sysv_ret_mem hd (X86WP.Heap.SepProp.Satisfies.mono hmem hm)
  · intro ra s' hres
    intro m hm
    apply hret s' hres m
    exact X86WP.Heap.sat_join_owned (by decide)
      (sep_mono (fun _ h => h) (fun _ h => X86WP.Heap.sat_join_owned hd h) hm)

/-- **A tail jump to a contract, over the heap layer**: at the jump the stack is back at the function's
entry (`rsp` holds the return address `ra`), and the caller's assertion holds the return cell, the callee's
grant just below rsp, the callee's `pre` and the frame `R`; every outcome of the callee is an exit. -/
theorem wpS_jmpH {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P : X86WP.Heap.SepProp} {a : BitVec 64}
    (htgt : ∀ m, X86WP.Heap.SepProp.Satisfies P m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr a)
    {c : Contract α} {d : Nat} (hc : c.Meets d (Int64.ofBitVec a)) {x : α} {R : X86WP.Heap.SepProp}
    {ra : Int64} (hd : d ≤ 2 ^ 64)
    (hmem : X86WP.Heap.SepProp.Entails P
      (X86WP.Heap.SepProp.sepConj (X86WP.Heap.pointsTo64 (s.regs.get64 .rsp) ra.toBitVec)
        (X86WP.Heap.SepProp.sepConj (X86WP.Heap.memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 d) d)
          (X86WP.Heap.SepProp.sepConj (c.pre x s.noMem) R))))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : s.df = false) (hargs : c.args x s.noMem)
    (hout : ∀ m st, X86WP.Heap.SepProp.Satisfies P m →
      c.Outcome d x R ra { s with dmem := m } st → E st.pc st.data)
    (hacc : c.acc x s.noMem) (hstk : StackOK d s) :
    wpS (.instr (.regular aw .W64 (.jmp tgt)) :: rest) Q E s (X86WP.Heap.SepProp.Satisfies P) := by
  refine wpS_jmp_meets htgt hc (ra := ra) (R := R) ?_ hargs hacc hstk hout
  intro m hm
  refine ⟨hal, hdf, ?_⟩
  have h1 := X86WP.Heap.SepProp.Satisfies.mono hmem hm
  have h2 := X86WP.Heap.sat_split_retCell h1
  exact sep_mono (fun _ h => h) (fun _ h => X86WP.Heap.sat_split_region hd h) h2

theorem wpS_callHe {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P : X86WP.Heap.SepProp} {e : Int64}
    (htgt : ∀ m, X86WP.Heap.SepProp.Satisfies P m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    {c : Contract α} {d : Nat} (hc : c.Meets d e) {x : α} {F : X86WP.Heap.SepProp}
    (hd : d ≤ 2 ^ 64)
    (hmem : X86WP.Heap.SepProp.Entails P
      (X86WP.Heap.SepProp.sepConj (X86WP.Heap.memRegion (s.regs.get64 .rsp - 8) 8)
        (X86WP.Heap.SepProp.sepConj
          (X86WP.Heap.memRegion (s.regs.get64 .rsp - 8 - BitVec.ofNat 64 d) d)
          (X86WP.Heap.SepProp.sepConj (c.pre x (callEntry s 0).noMem) F))))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hargs : c.args x (callEntry s 0).noMem)
    (hret : ∀ s' : MachineData, c.res x (callEntry s 0).noMem (afterCall s s').noMem →
      wpS rest Q E (afterCall s s') (X86WP.Heap.SepProp.Satisfies
        (X86WP.Heap.SepProp.sepConj (X86WP.Heap.memRegion (s.regs.get64 .rsp - 8) 8)
          (X86WP.Heap.SepProp.sepConj
            (X86WP.Heap.memRegion (s.regs.get64 .rsp - 8 - BitVec.ofNat 64 d) d)
            (X86WP.Heap.SepProp.sepConj (c.post x (callEntry s 0).noMem (afterCall s s').noMem) F)))))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), c.ends x (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ X86WP.Heap.SepProp.anyHeap ∗ F) → E a' s')
    (hacc : c.acc x (callEntry s 0).noMem) (hstk : StackAt d (s.regs.get64 .rsp - 8)) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (X86WP.Heap.SepProp.Satisfies P) :=
  wpS_callH (a := e.toBitVec) htgt (by rw [Int64.ofBitVec_toBitVec]; exact hc) hd hmem hal hdf hargs hret hend
    hacc hstk

/-- `wpS_jmpH` with the target read from the contract's entry `e` (`xjmpH` uses this form). -/
theorem wpS_jmpHe {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P : X86WP.Heap.SepProp} {e : Int64}
    (htgt : ∀ m, X86WP.Heap.SepProp.Satisfies P m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    {c : Contract α} {d : Nat} (hc : c.Meets d e) {x : α} {R : X86WP.Heap.SepProp}
    {ra : Int64} (hd : d ≤ 2 ^ 64)
    (hmem : X86WP.Heap.SepProp.Entails P
      (X86WP.Heap.SepProp.sepConj (X86WP.Heap.pointsTo64 (s.regs.get64 .rsp) ra.toBitVec)
        (X86WP.Heap.SepProp.sepConj (X86WP.Heap.memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 d) d)
          (X86WP.Heap.SepProp.sepConj (c.pre x s.noMem) R))))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : s.df = false) (hargs : c.args x s.noMem)
    (hout : ∀ m st, X86WP.Heap.SepProp.Satisfies P m →
      c.Outcome d x R ra { s with dmem := m } st → E st.pc st.data)
    (hacc : c.acc x s.noMem) (hstk : StackOK d s) :
    wpS (.instr (.regular aw .W64 (.jmp tgt)) :: rest) Q E s (X86WP.Heap.SepProp.Satisfies P) :=
  wpS_jmpH (a := e.toBitVec) htgt (by rw [Int64.ofBitVec_toBitVec]; exact hc) hd hmem hal hdf hargs hout
    hacc hstk

end X86WP
