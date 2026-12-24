import ConLecheX86.F2.Prove.Walk.LrEnds
import ConLecheX86.F2.Prove.Walk.LrQtKid

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.Walk.Wn (keyN)

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

variable {V : Tables2} {Λ : LvSide} [XHost]

def outQ : Program := ⸨prog|
  popq %rbx
  retq⸩

theorem outQ_tail {ι : Type} (C : Cuts ι) {Q : MachineData → Prop} {n dm dd : Nat} {x : LrArgs V Λ} {R : SepProp} {ra : Int64} {t : MachineData}
    (hstk : StackOK dd t) (hdd : dd < 2 ^ 64) (h48 : 48 ≤ dd) (h13t : t.regs.r13.toBitVec = keyN 0 (dOf t) x.gen.toNat) (c : LSt V Λ) (r : Nat) {s : MachineData}
    (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64) (hbp : s.regs.rbp.toBitVec.toNat = dOf t) (h12 : s.regs.r12 = t.regs.r12)
    (h13 : s.regs.r13.toBitVec = keyN 0 (dOf t) x.gen.toNat) (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false)
    (hax : s.regs.rax.toBitVec.toNat = r) (hd : GoDone x t r c.st) (hdr : (c.st.decodeE r).isSome) (hc : LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c) {z : Program} :
    wpS (outQ ++ z) Q (fun a s' => Runs a s' (C.Tgt (PostL V Λ dm dd x R ra t) n)) s (Satisfies (frameQ t ra dd ∗ (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∗ R))) := by
  have hrd : RdOK s.regs.rsp.toBitVec 16 := by
    have := StackOK.rd hstk hdd (j := 8) (n := 16) (by lia) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec by rw [hsp]] at this
  have e8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec := hsp.symm
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  obtain ⟨L, hL⟩ : ∃ L : SepProp, L = lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec c := ⟨_, rfl⟩
  rw [← hL]
  simp only [frameQ]
  rw [e8, e0]
  simp only [outQ, List.cons_append, List.nil_append]
  xstep 2
  xend
  refine lr_ret (v := ra.toBitVec) hdd c ?_ hdf ⟨rfl, ?_, h12, ?_, h14, h15⟩ ?_ ?_ hc ?_
  · show s.regs.rsp.toBitVec + 16#64 = _
    rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · exact UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq hbp)
  · exact UInt64.toBitVec_inj.mp (h13.trans h13t.symm)
  · show GoDone x t s.regs.rax.toBitVec.toNat c.st
    rw [hax]; exact hd
  · show (c.st.decodeE s.regs.rax.toBitVec.toNat).isSome
    rw [hax]; exact hdr
  · rw [← e0, ← e8, hL] at hm
    refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left (frameQ_fold (r0 := t.regs.rsp.toBitVec) (c := t.regs.rbx.toBitVec) (by lia) hdd))) ?_
    xsep hm

namespace T

theorem out_tail {Q : MachineData → Prop} {n : Nat} {dm dd : Nat} {x : LrArgs V Λ}
    {R : SepProp} {ra : Int64} {t : MachineData} (G : Given V Λ dm dd x t) (c : LSt V Λ) (r : Nat) {s : MachineData}
    (hpre : ((cuts V Λ dd x R ra t).pre (.out c r)) s) {z : Program} :
    wpS (outQ ++ z) Q (fun a s' => Runs a s' ((cuts V Λ dd x R ra t).Tgt (PostL V Λ dm dd x R ra t) n)) s
      (Satisfies (frameQ t ra dd ∗ (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∗ R))) := by
  obtain ⟨⟨hsp, -, hbp, h12, h13, h14, h15, hdf, hg⟩, hax, hrun, hfix, hdr, hc⟩ := hpre
  obtain ⟨-, -, -, -, -, -, hr13, hlim, -, hrsp⟩ := id G.args
  simp only [MachineData.noMem] at hr13 hrsp
  exact outQ_tail _ G.stk G.dd64 (by lia) hr13 c r hsp hbp h12 h13 h14 h15 hdf hax ⟨hrun, hfix⟩ hdr hc

/-- The way out at its label. -/
theorem r_out {k : Nat} (hk : XInfixAt SpineCode.code_inst_lr_go_t k) {dm dd : Nat} (x : LrArgs V Λ)
    (R : SepProp) (ra : Int64) (t : MachineData) (G : Given V Λ dm dd x t) (c : LSt V Λ) (r : Nat) :
    (cuts V Λ dd x R ra t).Region (PostL V Λ dm dd x R ra t) (.out c r) := by
  xenter hk
  xstep 1
  exact out_tail G (R := R) (ra := ra) c r hpre (z := [])

end T

end ConLecheX86.F2.Prove.Walk.Lr
