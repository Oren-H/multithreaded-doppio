import ConLecheX86.F2.Store.GivenReads
import ConLecheX86.F2.Prove.Store.FixMissRun2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Store.HotRun

variable [XHost]

omit [XHost] in
/-- The list of 32-bit slots in the tables' cells and the arena's list of units are one assertion. -/
theorem slots_eq : ∀ (vs : List (BitVec 32)) (a : BitVec 64),
    ConLecheX86.Prove.Store.pointsToWords32 a vs = X86WP.Heap.pointsToWords32 a vs
  | [], _ => rfl
  | v :: vs, a => by
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons, X86WP.Heap.pointsToWords32_cons, slots_eq vs]

omit [XHost] in
/-- The slot at number `idx` of a table of 32-bit slots. -/
theorem rd_slotU {P F : SepProp} {a idx : BitVec 64} {vs : List (BitVec 32)}
    (h : P ⊢ ConLecheX86.Prove.Store.pointsToWords32 a vs ∗ F) (hb : idx.toNat < vs.length) :
    X86WP.MemRd (Satisfies P) (a + idx * 4#64) .W32 (vs.getD idx.toNat 0#32) := by
  rw [slots_eq] at h
  exact X86WP.Heap.MemRd.of_words32_ix0 rfl rfl h hb

omit [XHost] in
/-- The two units behind the header of the node at unit `idx`. -/
theorem rd_keyU {P F : SepProp} {a idx : BitVec 64} {us : List (BitVec 32)}
    (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F) (hb : idx.toNat + 2 < us.length) :
    X86WP.MemRd (Satisfies P) (a + idx * 4#64 + 4#64) .W64 (u64At us (idx.toNat + 1)) :=
  MemRd.of_words32_ix_u64U (c := 4) rfl rfl rfl rfl h (by omega)

set_option maxHeartbeats 1000000 in
/-- **A new node and its slot**: the arena's top stepped by three, the handle `rax` into the slot `rdx`, the header `r11d`
and the key `r9` into the node's three units. -/
theorem wpS_hotPut {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {u : MachineData}
    {P F : SepProp} {us vs : List (BitVec 32)} {topv : BitVec 64}
    (h : P ⊢ X86WP.Heap.pointsToWords32 u.regs.r15.toBitVec us ∗
      ConLecheX86.Prove.Store.pointsToWords32 u.regs.r8.toBitVec vs ∗
      ((u.regs.r14.toBitVec + 72#64) ↦₆₄ topv) ∗ F)
    (hB : WrOK (u.regs.r15.toBitVec + u.regs.rax.toBitVec * 4#64) (4 * (us.length - u.regs.rax.toBitVec.toNat))) (hT : WrOK u.regs.r8.toBitVec (4 * vs.length))
    (hS : WrOK u.regs.r14.toBitVec 4096) (hl : us.length ≤ 2 ^ 32)
    (hp : u.regs.rax.toBitVec.toNat + 3 ≤ us.length) (hi : u.regs.rdx.toBitVec.toNat < vs.length)
    (k : ∀ st, wpS rest Q E { u with status := st }
      (Satisfies (X86WP.Heap.pointsToWords32 u.regs.r15.toBitVec
          (((us.set u.regs.rax.toBitVec.toNat (BitVec.setWidth 32 u.regs.r11.toBitVec)).set
            (u.regs.rax.toBitVec.toNat + 1) (BitVec.extractLsb' 0 32 u.regs.r9.toBitVec)).set
            (u.regs.rax.toBitVec.toNat + 1 + 1) (BitVec.extractLsb' 32 32 u.regs.r9.toBitVec)) ∗
        ConLecheX86.Prove.Store.pointsToWords32 u.regs.r8.toBitVec
          (vs.set u.regs.rdx.toBitVec.toNat (BitVec.setWidth 32 u.regs.rax.toBitVec)) ∗
        ((u.regs.r14.toBitVec + 72#64) ↦₆₄ (topv + 3#64)) ∗ F))) :
    wpS (⸨prog|
      addq $3, 72(%r14)
      movl %eax, (%r8,%rdx,4)
      movl %r11d, 0(%r15,%rax,4)
      movq %r9, 4(%r15,%rax,4)⸩ ++ rest) Q E u (Satisfies P) := by
  simp only [slots_eq] at h k
  refine wpS_conseq (fun _ hm => Satisfies.mono h hm) ?_
  simp only [List.cons_append, List.nil_append]
  have aT := FixRun.acc_unit0 (n := 4) (idx := u.regs.rdx.toBitVec) hT (by omega)
  xstep 4
  exact wpS_conseq (fun _ hm => Satisfies.mono (by xent) hm) (k _)

set_option maxHeartbeats 1000000 in
/-- **A new node behind its younger child**, which takes no slot. -/
theorem wpS_hotNew {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {u : MachineData}
    {P F : SepProp} {us : List (BitVec 32)} {topv : BitVec 64}
    (h : P ⊢ X86WP.Heap.pointsToWords32 u.regs.r15.toBitVec us ∗ ((u.regs.r14.toBitVec + 72#64) ↦₆₄ topv) ∗ F)
    (hB : WrOK (u.regs.r15.toBitVec + u.regs.rax.toBitVec * 4#64) (4 * (us.length - u.regs.rax.toBitVec.toNat))) (hS : WrOK u.regs.r14.toBitVec 4096) (hl : us.length ≤ 2 ^ 32)
    (hp : u.regs.rax.toBitVec.toNat + 3 ≤ us.length)
    (k : ∀ st, wpS rest Q E { u with status := st }
      (Satisfies (X86WP.Heap.pointsToWords32 u.regs.r15.toBitVec
          (((us.set u.regs.rax.toBitVec.toNat (BitVec.setWidth 32 u.regs.r11.toBitVec)).set
            (u.regs.rax.toBitVec.toNat + 1) (BitVec.extractLsb' 0 32 u.regs.r9.toBitVec)).set
            (u.regs.rax.toBitVec.toNat + 1 + 1) (BitVec.extractLsb' 32 32 u.regs.r9.toBitVec)) ∗
        ((u.regs.r14.toBitVec + 72#64) ↦₆₄ (topv + 3#64)) ∗ F))) :
    wpS (⸨prog|
      addq $3, 72(%r14)
      movl %r11d, 0(%r15,%rax,4)
      movq %r9, 4(%r15,%rax,4)⸩ ++ rest) Q E u (Satisfies P) := by
  refine wpS_conseq (fun _ hm => Satisfies.mono h hm) ?_
  simp only [List.cons_append, List.nil_append]
  xstep 3
  exact wpS_conseq (fun _ hm => Satisfies.mono (by xent) hm) (k _)

end ConLecheX86.F2.Prove.Store.HotRun
