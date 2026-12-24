import ConLecheX86.F2.Prove.Walk.LrEnds
import ConLecheX86.F2.Prove.Walk.LrBKid

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.Walk.GoM (node_at frame3 fold3)
open ConLecheX86.F2.Prove.Walk.Wn (keyN slotN nPut nRes wnWords oWn)

namespace ConLecheX86.F2.Prove.Walk.Lr.B
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

variable {V : Tables2} {Λ : LvSide}

variable [XHost]

set_option maxHeartbeats 16000000 in
/-- **The entry.** -/
theorem r_entry {k : Nat} (hk : XInfixAt LrBCode.code_inst_lr_go_b k) {dm dd : Nat} (x : LrArgs V Λ)
    (R : SepProp) (ra : Int64) (t : MachineData) (G : Given V Λ dm dd x t)
    (hover : ∀ s, (cuts V Λ dd x R ra t).pre .miss s → (cuts V Λ dd x R ra t).mem .miss s s.dmem → Runs (Kraken.Labels.label! "wk_over_m") s (PostL V Λ dm dd x R ra t)) :
    (cuts V Λ dd x R ra t).Region (PostL V Λ dm dd x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hdi, hown⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hP, hdi32, hdecT, hlpT, hdl, hcutT, hr13, hlim, hrsp⟩ := id G.args
  obtain ⟨hsa, hva, hwW, hrA, ⟨hwT, hwK⟩, hla⟩ := id G.acc
  have hstk := G.stk
  have hdd := G.dd64
  simp only [MachineData.noMem] at hdi32 hdecT hlpT hdl hcutT hr13 hrsp hsa hva hwT hla
  have hc0 : LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec (LSt.init x) := LOK.init hP hva hla
  have hsp' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  obtain ⟨hno, hnum, hg1, hni, hold, -⟩ := hc0.memo
  have hkey : s.regs.r13.toBitVec + s.regs.rdi.toBitVec = keyL x t := by
    rw [h13, hdi]; exact Wn.keyN_add hdi32 hdl hg1 (hnum ▸ hno.num) hr13 rfl
  have hj := Wn.slotN_lt (keyL x t)
  have hrR : RdOK s.regs.rsp.toBitVec 8 := by
    have := hstk.1.sub dd 8 (by lia)
    rwa [BitVec.sub_add_cancel, ← hsp'] at this
  have hwT' : WrOK (s.regs.r14.toBitVec + oWn) (8 * wnWords) := by rw [h14]; exact hwT
  simp only [lrCells, LSt.init, GoN.WalkCellsM, GoN.WalkCells]
  rw [← h14, ← h15, ← hsp']
  obtain ⟨K, hK⟩ : ∃ K : BitVec 64, K = keyL x t := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : BitVec 64, Y = BitVec.ofNat 64 (2 * slotN K) := ⟨_, rfl⟩
  rw [← hK] at hkey hj
  xstep 4
  rw [hkey, Wn.slotN_reg, ← hY]
  refine Wn.wpS_ncmp (c := x.ws.nst) (j := slotN K) (F := ?F) (S := s.regs.r14.toBitVec) rfl hno.len hj hY hwT' ?hF ?_
  case hF => simp only [GoN.OldPart]; xent
  xstep 1
  ·
    xcut .miss
    · exact ⟨hsp, hsaved, hdf, hdi, hK, by rw [hY, hK]; show _ = x.pl.off; rw [hown]; rfl⟩
    · rw [hsp', h14, h15] at hm
      simp only [lrCells, LSt.init, GoN.WalkCellsM, GoN.WalkCells, GoN.OldPart]
      xsep hm
  xstep 1
  ·
    refine exit_runs (fun m hm => Runs.mono (hover _ ⟨hsp, hsaved, hdf, hdi, hK, by rw [hY, hK]; show _ = x.pl.off; rw [hown]; rfl⟩ ?_) (fun _ h => Or.inl h))
    rw [hsp', h14, h15] at hm
    simp only [cuts, lrCells, LSt.init, GoN.WalkCellsM, GoN.WalkCells, GoN.OldPart]
    xsep hm
  ·
    have hke : Wn.nKey x.ws.nst.wn (slotN K) = K := by
      have h1 : (Wn.nKey x.ws.nst.wn (slotN K)).ult K = false := by assumption
      have h2 : K.ult (Wn.nKey x.ws.nst.wn (slotN K)) = false := by assumption
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h1 h2
      exact BitVec.eq_of_toNat_eq (Nat.le_antisymm h2 h1)
    refine Wn.wpS_nload (c := x.ws.nst) (j := slotN K) (F := ?F) (S := s.regs.r14.toBitVec) rfl hno.len hj hY hwT' ?hF ?_
    case hF => xent
    obtain ⟨W, hW⟩ : ∃ W : BitVec 32, W = Wn.nRes x.ws.nst.wn (slotN K) := ⟨_, rfl⟩
    rw [← hW]
    have hst := num_hit hni hdi32 hdl (by rw [hK] at hke; exact hke) hdecT (lp_of hP.ok.wf hdecT hlpT)
    rw [show nRes (LSt.init x).ws.nst.wn (slotN (keyN t.regs.rdi.toBitVec.toNat (dOf t) x.gen.toNat)) = W by rw [hW, hK]; rfl] at hst
    have hres : (BitVec.setWidth 64 W).toNat = W.toNat := by
      rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans W.isLt (by decide))
    have hgd : GoDone x t W.toNat x.st := by
      show go _ _ _ _ x.k _ _ _ = _ ∧ Fix (go _ _ _ _ x.k _ _) _ _
      rw [hP.kn]
      exact ⟨hst.1 _ ⟨hP.ok.wf2, hP.ok.wf2, Ext.refl _⟩, hst.1⟩
    xrun hk
    xend
    refine lr_ret (v := ra.toBitVec) hdd (LSt.init x) ?_ hdf hsaved ?_ ?_ hc0 ?_
    · show s.regs.rsp.toBitVec + 8#64 = _
      rw [hsp']
    · rw [show _ = _ from hres]; exact hgd
    · rw [show _ = _ from hres]; exact hst.2
    · rw [hsp', h14, h15] at hm
      simp only [lrCells, LSt.init, GoN.WalkCellsM, GoN.WalkCells, GoN.OldPart]
      xsep hm

set_option maxHeartbeats 16000000 in
theorem out_tail {Q : MachineData → Prop} {n : Nat} {dm dd : Nat} {x : LrArgs V Λ}
    {R : SepProp} {ra : Int64} {t : MachineData} (G : Given V Λ dm dd x t) (c : LSt V Λ) (r : Nat) {s : MachineData}
    (hpre : ((cuts V Λ dd x R ra t).pre (.out c r)) s) {z : Program} :
    wpS (outT ++ z) Q (fun a s' => Runs a s' ((cuts V Λ dd x R ra t).Tgt (PostL V Λ dm dd x R ra t) n)) s
      (Satisfies (frameL x t ra dd ⟨0, 0, .bvar 0, 0, 0, 0⟩ 24 ∗ (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∗ R))) := by
  obtain ⟨⟨hsp, -, hbp, h12, h13, h14, h15, hdf, hg⟩, hax, hrun, hfix, hdr, hc⟩ := hpre
  obtain ⟨hP, hdi32, hdecT, hlpT, hdl, hcutT, hr13, hlim, hrsp⟩ := id G.args
  obtain ⟨hsa, hva, hwW, hrA, ⟨hwT, hwK⟩, hla⟩ := id G.acc
  have hstk := G.stk
  have hdd := G.dd64
  simp only [MachineData.noMem] at hdi32 hdecT hlpT hdl hcutT hr13 hrsp hsa hva hwT hla
  have hroom := G.room.2.2
  have hdd48 : 48 + (dm - 672) ≤ dd := G.dd48
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by have := G.r48; lia
  have hr32 : r < 2 ^ 32 := handle_lt32' hc.ok hdr
  replace hwT : WrOK (s.regs.r14.toBitVec + oWn) (8 * wnWords) := by rw [h14]; exact hwT
  replace hwK : ConLecheX86.Hand.Kept.WkTab.WkAcc s.regs.r14.toBitVec := by rw [h14]; exact hwK
  have hrd : RdOK s.regs.rsp.toBitVec 32 := by
    have := StackOK.rd hstk hdd (j := 24) (n := 32) (by lia) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by rw [hsp]] at this
  have e24 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec := hsp.symm
  have e16 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hres : (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = r := by
    rw [BitVec.toNat_setWidth, hax]; exact Nat.mod_eq_of_lt hr32
  have hpw := put_num (t := t) hc (BitVec.setWidth 32 s.regs.rax.toBitVec)
  simp only [frameL, ite_true, frame3, lrCells, GoN.WalkCellsM, GoN.WalkCells]
  rw [e24, e16, e8, e0, ← h14, ← h15]
  simp only [outT, List.cons_append, List.nil_append]
  xstep 3
  refine Wn.wpS_nput (c := c.ws.nst) (i := x.pl) (e := hOf t) (d := dOf t) (F := ?F) (S := s.regs.r14.toBitVec) rfl hc.memo.1 G.pl ?hcx ?hdx hwT hwK ?hF ?_
  case hcx => rfl
  case hdx => show keyL x t = _; rw [hc.memo.2.1]
  case hF => simp only [GoN.OldPart]; xent
  xstep
  xend
  refine lr_ret (v := ra.toBitVec) hdd { c with ws := c.ws.put x.pl (hOf t) (dOf t) (BitVec.setWidth 32 s.regs.rax.toBitVec) } ?_ hdf
    ⟨rfl, ?_, h12, ?_, h14, h15⟩ ?_ ?_ ?_ ?_
  · show s.regs.rsp.toBitVec + 32#64 = _
    rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · exact UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq hbp)
  · exact UInt64.toBitVec_inj.mp (h13.trans hr13.symm)
  · show GoDone x t s.regs.rax.toBitVec.toNat c.st
    rw [hax]; exact ⟨hrun, hfix⟩
  · show (c.st.decodeE s.regs.rax.toBitVec.toNat).isSome
    rw [hax]; exact hdr
  · exact hc.put G.pl hdi32 hdl hP.kn hdecT (lp_of hP.ok.wf hdecT hlpT) hres hfix hdr
  · rw [← e0, ← e16, ← e8, ← e24, h14, h15] at hm
    refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left
      (fold3 (r0 := t.regs.rsp.toBitVec) (a := keyL x t) (b := slotL x t) (c := t.regs.rbx.toBitVec) (by lia) hdd))) ?_
    simp only [lrCells, GoN.WalkCellsM, GoN.WalkCells, GoN.markLaw_put, GoN.OldPart, hpw]
    simp only [GoN.MemN.put]
    xsep hm

/-- The way out at its label. -/
theorem r_out {k : Nat} (hk : XInfixAt LrBCode.code_inst_lr_go_b k) {dm dd : Nat} (x : LrArgs V Λ)
    (R : SepProp) (ra : Int64) (t : MachineData) (G : Given V Λ dm dd x t) (c : LSt V Λ) (r : Nat) :
    (cuts V Λ dd x R ra t).Region (PostL V Λ dm dd x R ra t) (.out c r) := by
  xenter hk
  xstep 1
  exact out_tail G (R := R) (ra := ra) c r hpre (z := [])

end ConLecheX86.F2.Prove.Walk.Lr.B
