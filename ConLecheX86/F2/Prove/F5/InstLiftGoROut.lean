import ConLecheX86.Prove.F5.InstLiftGoROut
import ConLecheX86.F2.Prove.F5.InstLiftGoEnds
import ConLecheX86.F2.Prove.Walk.KeyRule

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F5.InstLift.Go

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift ConLecheX86.Prove.F5.InstLift.Go

def putGen (g : Gens) (i : Walk.Wn.Place) (key : BitVec 64) (res : BitVec 32) : Gens := { g with nst := Walk.Wn.Key.putK g.nst i key res }

theorem il_out_memo {vs : Array Handle} {st st' : Store} {e c r : Nat} {n : Walk.Wn.NumSt} {g : Gens} (hwf : st.WF) (hvs : VsOK st vs) (hd : (st.decodeE e).isSome) (he : e < 2 ^ 32) (hc : c ≤ 65535)
    (hrun : ilw vs e c st = some (r, st')) (hwf' : st'.WF) (hm : ILMemo vs st' n g) {i : Walk.Wn.Place} (hi : Walk.Wn.IsPlace i) {res : BitVec 32} (hres : res.toNat = r) :
    ILMemo vs st' n (putGen g i (Walk.Wn.keyP e c n.num) res) :=
  ⟨Walk.Wn.Key.Memo.put hm.1 hi (Walk.Wn.keyP_of he hc hm.1.pos hm.1.lt)
    (Walk.Wn.Key.Says.mkP he hc hm.1.pos hm.1.lt (by unfold ILiftP; rw [hres]; exact IStable.of_run hwf hvs hd hrun (Ext.refl _) hwf')),
    (Walk.Wn.Key.putK_old ..).trans hm.2.1, (Walk.Wn.Key.putK_mark ..).trans hm.2.2⟩

variable [XHost]

set_option maxHeartbeats 1000000 in
theorem r_out {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go k) (V : Tables2) (mk dd : Nat) (x : GoArgs V) (pl : BitVec 64) (hpl : PlOK pl)
    (R : SepProp) (ra : Int64) (t : MachineData) (r : Nat) (ls : LS V) :
    (cuts V mk dd x pl R ra t).Region (OutW V mk dd x R ra t) (.out r ls) := by
  xenter hk
  obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hlimr, hlim48, hh32, hc, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64, htop, hcs, hracc, -, -⟩, hrun, hrax, hr32, hls⟩ := hpre
  obtain ⟨i, hi, rfl⟩ := hpl
  have hwN : WrOK (s.regs.r14.toBitVec + Walk.Wn.oWn) (8 * Walk.Wn.wnWords) := by rw [h14]; exact hwA.2.1
  have hwK : ConLecheX86.Hand.Kept.WkTab.WkAcc s.regs.r14.toBitVec := by rw [h14]; exact hwA.2.2.2
  have hres : (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = r := by rw [BitVec.toNat_setWidth, hrax]; exact Nat.mod_eq_of_lt hr32
  have hm2 := il_out_memo hiok.wf (il_vsOK hcs) hhd hh32 (Nat.le_of_lt hc) hrun hls.img.wf hls.memo hi hres
  simp only [Mem5, Pushed5, LSCells, ILCells, ILRange]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hrs, hws⟩ := il_stack_top hstk (n := 40) (by lia)
  rw [← hsp] at hrs hws
  rw [ht]
  xnormt
  as_aux_lemma =>
    xstep 6
    refine Walk.Wn.Key.wpS_putK (c := ls.gen.nst) (i := i) (F := ?F) (S := s.regs.r14.toBitVec) rfl hls.memo.1.ok hi ?hcx hwN hwK ?hF ?_
    case hcx => rfl
    case hF => xent
    xrun hk
    xend
    refine il_go_ret (by show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64; rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      hdf ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept (by lia) ?_
    rw [ht, il_region5 _ (by lia) hd64]
    refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
      (SepProp.sepConj_mono_left (il_post_of ls.st ls.img ls.vi (putGen ls.gen i (keyOf x t) (BitVec.setWidth 32 s.regs.rax.toBitVec)) ls.ws
        ⟨by rw [hrax]; exact hrun, hls.img, hls.vok, hls.vacc, hls.grow, hls.len, hm2, hls.stamps, hls.live⟩)))) ?_
    rw [h14, h15] at hm
    simp only [ILCells, ILRange, putGen]
    xsep hm

end ConLecheX86.F2.Prove.F5.InstLift.Go
