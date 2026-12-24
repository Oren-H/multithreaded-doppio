import X86WP.Loop.Tactic
import X86WP.Heap.Store
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp

namespace ConLecheX86.Prove.F11.Blk.IndBand

variable [XHost]

/-- The store band of `b1` (text: `ib_install.s`, the eleven instructions after `callq ib_caps_at`). -/
def band : Program := ⸨prog|
  movq %r13, %rax
  imulq $40, %rax, %rax
  addq 48(%rbx), %rax
  movl 0(%rax), %ecx
  movl %ecx, 8(%r12)
  movl 8(%rax), %ecx
  movl %ecx, 12(%r12)
  movq 24(%rax), %rcx
  movq %rcx, 16(%r12)
  movq 8(%rbp,%r13,8), %rcx
  movq %rcx, 48(%r12)⸩

/-- The member entry's address: header word 6 (`SH_MEMBERS`) plus `40 i`. -/
abbrev entA (hdr : List (BitVec 64)) (i : Nat) : BitVec 64 := hdr.getD 6 0#64 + BitVec.ofNat 64 (40 * i)

/-- Word 1 after the two `movl` stores: the entry's word 0 low half, then its word 1 low half. -/
abbrev word1 (w1 : BitVec 64) (ent : List (BitVec 64)) : BitVec 64 :=
  putW (putW w1 0 .W32 (BitVec.setWidth 32 (ent.getD 0 0#64 >>> 0))) 4 .W32
    (BitVec.setWidth 32 (ent.getD 1 0#64 >>> 0))

/-- The memory the band reads and writes, beside any frame `F`. -/
abbrev bandMem (s : MachineData) (hdr ent qws : List (BitVec 64)) (i : Nat) (v1 v2 v6 : BitVec 64)
    (F : SepProp) : SepProp :=
  (s.regs.rbx.toBitVec ↦₆₄ᵣ* hdr) ∗ (entA hdr i ↦₆₄ᵣ* ent) ∗ (s.regs.rbp.toBitVec ↦₆₄* qws) ∗
    ((s.regs.r12.toBitVec + 8#64) ↦₆₄ v1) ∗ ((s.regs.r12.toBitVec + 16#64) ↦₆₄ v2) ∗
    ((s.regs.r12.toBitVec + 48#64) ↦₆₄ v6) ∗ F

set_option maxHeartbeats 1000000 in
/-- **The store band of `b1`** (`band`), for any frame `F` and any rest of the program: from the state after
`ib_caps_at` returns to the one before `xorl %edi, %edi`. -/
theorem band_meets {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    (s : MachineData) (F : SepProp) (hdr ent qws : List (BitVec 64)) (i : Nat) (w1 w2 w6 : BitVec 64)
    (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 i) (hi : i < 2 ^ 40)
    (hlH : hdr.length = 9) (hlE : ent.length = 5) (hq : i + 2 ≤ qws.length)
    (hRH : RdOK s.regs.rbx.toBitVec 72) (hRE : RdOK (entA hdr i) 40)
    (hRQ : RdOK s.regs.rbp.toBitVec (8 * qws.length))
    (hW8 : WrOK (s.regs.r12.toBitVec + 8#64) 8) (hW16 : WrOK (s.regs.r12.toBitVec + 16#64) 8)
    (h48x : WrOK (s.regs.r12.toBitVec + 48#64) 8)
    (h : ∀ f : StatusFlags, wpS rest Q E
      { s with regs := { s.regs with rax := ⟨entA hdr i⟩, rcx := ⟨qws.getD (i + 1) 0#64⟩ }, status := f }
      (Satisfies (bandMem s hdr ent qws i (word1 w1 ent) (ent.getD 3 0#64) (qws.getD (i + 1) 0#64) F))) :
    wpS (band ++ rest) Q E s (Satisfies (bandMem s hdr ent qws i w1 w2 w6 F)) := by
  simp only [band, List.cons_append, List.nil_append]
  have hEa : hdr.getD 6 0#64 + BitVec.ofNat 64 (40 * i) = hdr.getD 6 0#64 + s.regs.r13.toBitVec * 40#64 := by
    rw [hr13]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_mul]
    rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
    omega
  have hRE' : RdOK (hdr.getD 6 0#64 + s.regs.r13.toBitVec * 40#64) 40 := by rw [← hEa]; exact hRE
  dsimp only [bandMem, entA]
  rw [hEa]
  xstep 3
  generalize hea : hdr.getD 6 0#64 + s.regs.r13.toBitVec * 40#64 = ea at hRE' ⊢
  have hR0 : RdOK ea 4 := hRE'.within (by simp)
  have hR8 : RdOK (ea + 8#64) 4 := hRE'.within (by bv_omega)
  have hR24 : RdOK (ea + 24#64) 8 := hRE'.within (by bv_omega)
  have hW8a : WrOK (s.regs.r12.toBitVec + 8#64) 4 := hW8.within (by simp)
  have hPart12 : WrOK (s.regs.r12.toBitVec + 12#64) 4 := hW8.within (by bv_omega)
  have hr13N : s.regs.r13.toBitVec.toNat = i := by rw [hr13, BitVec.toNat_ofNat]; omega
  xstep
  have hEA : entA hdr i = ea := hEa.trans hea
  have hf := h (Flags.add (hdr.getD 6 0#64) (s.regs.r13.toBitVec * 40#64))
  rw [hEA] at hf
  rw [hr13N]
  refine wpS_conseq (fun m hm => ?_) hf
  dsimp only [bandMem, entA, word1]
  rw [hEa, hea]
  exact SepProp.Satisfies.mono (by xent) hm

end ConLecheX86.Prove.F11.Blk.IndBand
