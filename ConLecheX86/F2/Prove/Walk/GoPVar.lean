import ConLecheX86.F2.Prove.Walk.GoPBase
import ConLecheX86.F2.Prove.Walk.GoMBinBase
import ConLecheX86.F2.Store.BvarNeg

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Walk
open ConLecheX86.Prove.Walk.GoP

namespace ConLecheX86.F2.Prove.Walk.GoP
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

open ConLecheX86.F2.Prove.Walk.GoM (rbin_rd32 rbin_acc rbin_rdarg rbin_accarg)

/-- **The walk's answer at a variable of a node that fits** is the value itself, at any state between children. -/
theorem var_run {V : Tables2} {x : GoPArgs V} (hkn : x.k ≤ x.vs.length) {S : BitVec 64} {y : Mid V} (hy : MidOK x S y) (hwf : x.st.WF)
    {c i d : Nat} {E : Expr} (hv : x.st.viewE? c = some (.bvar i)) (hE : x.st.decodeE c = some E) (hcut : lbrCut x.st c d = false)
    (hdi : d ≤ i) (hf : Fit x d E) :
    i - d < x.vs.length ∧ Run x c d y.st y.st (x.vs.getD (x.vs.length - 1 - (i - d)) 0#32).toNat := by
  obtain ⟨b, hb, hEb, hs⟩ := hf
  have hj : i - d < b := Wn.bvar_below hwf hv hE hEb hdi
  have hw := args_get x.toGoArgs (i := x.vs.length - 1 - (i - d)) (by lia)
  have hcy : lbrCut y.st c d = false := (ConLecheX86.F2.Prove.Walk.lbrCut_ext hy.ext hE _).trans hcut
  exact ⟨by lia, (enter_go hcy).trans (go_bvar_arg (hy.ext.viewE? hv) (by lia) hkn (by rw [args_size]; exact Nat.le_refl _) hw
    (Or.inr ((hs.ext hy.ad0 hy.ext).at hj hw d)) hdi)⟩

variable [XHost]

theorem var_step {V : Tables2} {x : GoPArgs V} (hkn : x.k ≤ x.vs.length) (htop : 4 * x.vs.length ≤ x.top.toNat) {S : BitVec 64} {y : Mid V}
    (hy : MidOK x S y) (hwf : x.st.WF) {c i d : Nat} {Ec : Expr} (hv : x.st.viewE? c = some (.bvar i)) (hE : x.st.decodeE c = some Ec)
    (hcut : lbrCut x.st c d = false) (hdl : d < satLbr) (hf : Fit x d Ec)
    {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F1 F2 : SepProp}
    (hdi : s.regs.rdi.toBitVec.toNat = c) (hbp : s.regs.rbp.toBitVec.toNat = d) (h12 : s.regs.r12.toBitVec = x.top + s.regs.rbp.toBitVec * 4#64)
    (h1 : P ⊢ X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec y.img.us ∗ F1)
    (h2 : P ⊢ ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs ∗ F2)
    (hB : RdOK s.regs.r15.toBitVec (4 * y.img.us.length)) (hA : RdOK (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length))
    (h : ∀ W C, W.toNat < 2 ^ 32 → Run x c d y.st y.st W.toNat →
      wpS rest Q E { s with regs := { s.regs with rax := ⟨W⟩, rcx := ⟨C⟩ } } (Satisfies P)) :
    wpS (⸨prog|
      movslq 4(%r15,%rdi,4), %rcx
      movl -4(%r12,%rcx,4), %eax⸩ ++ rest) Q E s (Satisfies P) := by
  obtain ⟨hdi', hi16⟩ := bvar_facts hwf hv hcut hdl
  obtain ⟨hj, hrun⟩ := var_run hkn hy hwf hv hE hcut hdi' hf
  obtain ⟨v, hv', -, -, hwd, -, -⟩ := node_at hy.ok (decodeE_ext hy.ext hE)
  rw [hy.ext.viewE? hv] at hv'
  cases hv'
  have hneg : (y.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32).signExtend 64 = -BitVec.ofNat 64 i := by
    rw [hdi]; exact ConLecheX86.F2.Store.BvarNeg.neg_of_view hy.ok.arena (hy.ext.viewE? hv) hi16
  have hu : s.regs.rdi.toBitVec.toNat + 1 < y.img.us.length := by
    rw [show (Node.e (NodeE.bvar i)).units = 6 from rfl] at hwd
    rw [hdi]; exact Nat.lt_of_lt_of_le (by lia) hwd
  have hJ : (BitVec.ofNat 64 i - s.regs.rbp.toBitVec).toNat = i - d := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hbp]; lia
  have ha : s.regs.r12.toBitVec + -BitVec.ofNat 64 i * 4#64 = x.top + -(BitVec.ofNat 64 i - s.regs.rbp.toBitVec) * 4#64 := by
    rw [h12, BitVec.neg_sub, BitVec.add_assoc, ← BitVec.add_mul, BitVec.add_comm s.regs.rbp.toBitVec]
  have hr : X86WP.MemRd (Satisfies P) (s.regs.r12.toBitVec + -BitVec.ofNat 64 i * 4#64 + 18446744073709551612#64) .W32 (x.vs.getD (x.vs.length - 1 - (i - d)) 0#32) := by
    rw [ha]; exact rbin_rdarg (A := x.top) (vs := x.vs) (i - d) h2 hJ hj htop
  have ho : RdOK (s.regs.r12.toBitVec + -BitVec.ofNat 64 i * 4#64 + 18446744073709551612#64) 4 := by
    rw [ha]; exact rbin_accarg (i - d) hA hJ hj htop
  simp only [List.cons_append, List.nil_append]
  refine wpS_movsx (RdM.mem AddrEq.base_idx_disp (rbin_rd32 (B := s.regs.r15.toBitVec) (us := y.img.us) 4 1 h1 hu rfl) (rbin_acc 4 1 4 hB hu (by decide))) WrM.reg64 ?_
  xnorm
  rw [hneg]
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp hr ho)) WrM.reg32 ?_
  xnorm
  generalize x.vs.getD (x.vs.length - 1 - (i - d)) 0#32 = w at hrun ⊢
  have hw : (BitVec.setWidth 64 w).toNat = w.toNat := by
    have := w.isLt
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by lia)]
  exact h _ _ (by rw [hw]; exact w.isLt) (by rw [hw]; exact hrun)

end ConLecheX86.F2.Prove.Walk.GoP
