import ConLecheX86.F2.Prove.Walk.WalkReads
import ConLecheX86.F2.Prove.Walk.Shut0

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.GoN
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.Lr (kn_rd_ix kn_rd_arg kn_acc kn_acc_state kn_acc_arg)

/-- The depth less the index is the negative of the variable's place. -/
theorem var_place {r : BitVec 64} {i : Nat} (hi : r.toNat ≤ i) (h16 : i < 2 ^ 16) :
    (r - BitVec.ofNat 64 i).toNat = (2 ^ 64 - (i - r.toNat)) % 2 ^ 64 := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

variable [XHost]

/-- **The value of a variable, read in place.** -/
theorem wpS_var {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F1 F2 F3 : SepProp} {us vs : List (BitVec 32)}
    {top : BitVec 64} {i : Nat} (h1 : P ⊢ X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec us ∗ F1) (h2 : P ⊢ ((s.regs.r14.toBitVec + 448#64) ↦₆₄ top) ∗ F2)
    (h3 : P ⊢ ConLecheX86.Prove.Store.pointsToWords32 (top - BitVec.ofNat 64 (4 * vs.length)) vs ∗ F3)
    (hB : RdOK s.regs.r15.toBitVec (4 * us.length)) (hS : WrOK s.regs.r14.toBitVec 4096) (hA : RdOK (top - BitVec.ofNat 64 (4 * vs.length)) (4 * vs.length))
    (hT : 4 * vs.length ≤ top.toNat) (hu : s.regs.rdi.toBitVec.toNat + 2 + 1 < us.length) (hix : u64At us (s.regs.rdi.toBitVec.toNat + 2) = BitVec.ofNat 64 i)
    (hi : s.regs.rbp.toBitVec.toNat ≤ i) (h16 : i < 2 ^ 16) (hj : i - s.regs.rbp.toBitVec.toNat < vs.length)
    (h : wpS rest Q E
        { s with
          regs := { s.regs with
            rax := ⟨BitVec.setWidth 64 (vs.getD (vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat)) 0#32)⟩
            rcx := ⟨s.regs.rbp.toBitVec - BitVec.ofNat 64 i⟩
            r8 := ⟨top⟩ }
          status := Flags.sub s.regs.rbp.toBitVec (BitVec.ofNat 64 i) } (Satisfies P)) :
    wpS (⸨prog|
      movq %rbp, %rcx
      subq 8(%r15,%rdi,4), %rcx
      movq 448(%r14), %r8
      movl -4(%r8,%rcx,4), %eax⸩ ++ rest) Q E s (Satisfies P) := by
  have hr := var_place hi h16
  show wpS (_ :: _ :: _ :: _ :: rest) Q E s (Satisfies P)
  xstep 1
  refine wpS_sub (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp (kn_rd_ix (B := s.regs.r15.toBitVec) (r := s.regs.rdi.toBitVec) h1 hu)
    (kn_acc (r := s.regs.rdi.toBitVec) 8 8 hB (by omega)))) RdM.reg64 WrM.reg64 ?_
  rw [hix]
  xnorm
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (MemRd.of_pts64 h2) (kn_acc_state 448 hS (by decide)))) WrM.reg64 ?_
  xnorm
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp (kn_rd_arg (T := top) (r := s.regs.rbp.toBitVec - BitVec.ofNat 64 i) (vs := vs) h3 hT hr hj)
    (kn_acc_arg hA hT hr hj))) WrM.reg32 ?_
  xnorm
  exact h

end ConLecheX86.F2.Prove.Walk.GoN
