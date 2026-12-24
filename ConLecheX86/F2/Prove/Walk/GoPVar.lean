import ConLecheX86.F2.Prove.Walk.GoPBase
import ConLecheX86.F2.Prove.Walk.GoMBinBase

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Walk
open ConLecheX86.Prove.Walk.GoP

namespace ConLecheX86.F2.Prove.Walk.GoP
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

open ConLecheX86.F2.Prove.Walk.GoM (rbin_rd64 rbin_acc rbin_rdarg rbin_accarg)

/-- **The walk's answer at a variable of a node that fits** is the value itself, at any state between children. -/
theorem var_run {V : Tables2} {x : GoMArgs V} (hkn : x.k ≤ x.vs.length) {S : BitVec 64} {y : Mid V} (hy : MidOK x S y) (hwf : x.st.WF)
    {c i d : Nat} {E : Expr} (hv : x.st.viewE? c = some (.bvar i)) (hE : x.st.decodeE c = some E) (hcut : lbrCut x.st c d = false)
    (hdi : d ≤ i) (hf : Fit x d E) :
    i - d < x.vs.length ∧ Run x c d y.st y.st (x.vs.getD (x.vs.length - 1 - (i - d)) 0#32).toNat := by
  obtain ⟨b, hb, hEb, hs⟩ := hf
  have hj : i - d < b := Wn.bvar_below hwf hv hE hEb hdi
  have hw := args_get x.toGoArgs (i := x.vs.length - 1 - (i - d)) (by omega)
  have hcy : lbrCut y.st c d = false := (ConLecheX86.F2.Prove.Walk.lbrCut_ext hy.ext hE _).trans hcut
  exact ⟨by omega, (enter_go hcy).trans (go_bvar_arg (hy.ext.viewE? hv) (by omega) hkn (by rw [args_size]; exact Nat.le_refl _) hw
    (Or.inr ((hs.ext hy.ad0 hy.ext).at hj hw d)) hdi)⟩

variable [XHost]

/-- A read of 8 bytes at `c(%r14)` stays inside the state block. -/
theorem var_acc_state {S : BitVec 64} (c : Nat) (h : WrOK S 4096) (hc : c + 8 ≤ 4096) : RdOK (S + BitVec.ofNat 64 c) 8 :=
  RdOK.within_wr h (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

/-- **The value of a variable, read in place**: the four instructions leave in `rax` a handle `W` that is the walk's answer at the variable `c`, the store
unchanged. -/
theorem var_step {V : Tables2} {x : GoMArgs V} (hkn : x.k ≤ x.vs.length) (htop : 4 * x.vs.length ≤ x.top.toNat) {S : BitVec 64} {y : Mid V}
    (hy : MidOK x S y) (hwf : x.st.WF) {c i d : Nat} {Ec : Expr} (hv : x.st.viewE? c = some (.bvar i)) (hE : x.st.decodeE c = some Ec)
    (hcut : lbrCut x.st c d = false) (hdl : d < satLbr) (hf : Fit x d Ec)
    {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F1 F2 F3 : SepProp}
    (hdi : s.regs.rdi.toBitVec.toNat = c) (hbp : s.regs.rbp.toBitVec.toNat = d)
    (h1 : P ⊢ X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec y.img.us ∗ F1) (h2 : P ⊢ ((s.regs.r14.toBitVec + 448#64) ↦₆₄ x.top) ∗ F2)
    (h3 : P ⊢ ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs ∗ F3)
    (hB : RdOK s.regs.r15.toBitVec (4 * y.img.us.length)) (hS : WrOK s.regs.r14.toBitVec 4096)
    (hA : RdOK (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length))
    (h : ∀ W C f, W.toNat < 2 ^ 32 → Run x c d y.st y.st W.toNat →
      wpS rest Q E { s with regs := { s.regs with rax := ⟨W⟩, rcx := ⟨C⟩, r8 := ⟨x.top⟩ }, status := f } (Satisfies P)) :
    wpS (⸨prog|
      movq %rbp, %rcx
      subq 8(%r15,%rdi,4), %rcx
      movq 448(%r14), %r8
      movl -4(%r8,%rcx,4), %eax⸩ ++ rest) Q E s (Satisfies P) := by
  obtain ⟨hdi', hi16⟩ := bvar_facts hwf hv hcut hdl
  obtain ⟨hj, hrun⟩ := var_run hkn hy hwf hv hE hcut hdi' hf
  obtain ⟨v, hv', -, hfl, hwd, -, -⟩ := node_at hy.ok (decodeE_ext hy.ext hE)
  rw [hy.ext.viewE? hv] at hv'
  cases hv'
  have hix : u64At y.img.us (s.regs.rdi.toBitVec.toNat + 2) = BitVec.ofNat 64 i := by rw [hdi]; exact hfl
  have hu : s.regs.rdi.toBitVec.toNat + 2 + 1 < y.img.us.length := by
    rw [show (Node.e (NodeE.bvar i)).units = 6 from rfl] at hwd
    rw [hdi]; exact Nat.lt_of_lt_of_le (by omega) hwd
  have hJ : (BitVec.ofNat 64 i - s.regs.rbp.toBitVec).toNat = i - d := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hbp]; omega
  have hneg : s.regs.rbp.toBitVec - BitVec.ofNat 64 i = -(BitVec.ofNat 64 i - s.regs.rbp.toBitVec) := by
    rw [BitVec.neg_sub, BitVec.sub_eq_add_neg, BitVec.add_comm]
  simp only [List.cons_append, List.nil_append]
  xstep 1
  refine wpS_sub (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp (rbin_rd64 (B := s.regs.r15.toBitVec) (us := y.img.us) 8 2 h1 hu rfl)
    (rbin_acc 8 3 8 hB hu (by decide)))) RdM.reg64 WrM.reg64 ?_
  xnorm
  rw [hix]
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (MemRd.of_pts64 h2)
    (var_acc_state 448 hS (by decide)))) WrM.reg64 ?_
  xnorm
  rw [hneg]
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp (rbin_rdarg (A := x.top) (vs := x.vs) (i - d) h3 hJ hj htop)
    (rbin_accarg (i - d) hA hJ hj htop))) WrM.reg32 ?_
  xnorm
  generalize x.vs.getD (x.vs.length - 1 - (i - d)) 0#32 = w at hrun ⊢
  have hw : (BitVec.setWidth 64 w).toNat = w.toNat := by
    have := w.isLt
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  exact h _ _ _ (by rw [hw]; exact w.isLt) (by rw [hw]; exact hrun)

end ConLecheX86.F2.Prove.Walk.GoP
