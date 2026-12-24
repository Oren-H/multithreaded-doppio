import ConLecheX86.F2.Prove.Store.AppKey
import ConLecheX86.F2.Prove.Walk.GoPApp
import ConLecheX86.F2.Prove.Walk.GoMAppALem

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Walk
open ConLecheX86.Prove.Walk.GoP

namespace ConLecheX86.F2.Prove.Walk.GoP
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

open ConLecheX86.F2.Prove.Walk.GoCode

variable [XHost]

open ConLecheX86.F2.Prove.Store.MkApp (hdrApp5 hdrApp5_ok hdrApp5_fvr)
open ConLecheX86.F2.Prove.Store (Behind.behind_read Behind.behind_hit Behind.behind_miss Behind.max_reg Behind.tag_five)
open ConLecheX86.F2.Prove.Walk.GoM (rd_two_next acc_two_next rd_tag_back acc_tag_back rd_tag_at acc_tag_at)

set_option maxHeartbeats 16000000 in
theorem r_app_e {k : Nat} (hk : XInfixAt code_inst_rev_go_p k) {V : Tables2} {dm dd : Nat} (cal : CalleesM V dm)
    (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goPC V dm dd).args x t.noMem) (hacc : (goPC V dm dd).acc x t.noMem)
    (hstk : StackOK dd t) (_hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdd : dd < 2 ^ 64) (f a w : Nat) :
    (cuts V dm dd x R ra t).Region ((goPC V dm dd).Outcome dd x R ra t) (.app_e f a w) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept⟩, hv, hsi, hax, hw32, hrunf, hruna⟩ := hpre
  dsimp only [goPC, goMC] at hargs hacc
  have hy0 := MidOK.init (dm := dm) (dd := dd) hargs hacc
  obtain ⟨⟨hok, hvok, hAD, hkn, -, -, htop, hdi32, hdec, hbpL, hcut, hwl, hwb, -, hmi2, hsl, hlim, hrsp, -⟩, hfit, hcl⟩ := hargs
  obtain ⟨hsa, hva, hwT, hrA⟩ := hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hf, ha, ef, ea, hdf', hda', -⟩ := app_kids hok.wf hv hdec
  simp only [Handle] at hf ha
  have hf32 : f < 2 ^ 32 := by
    have : t.regs.rdi.toBitVec.toNat < 2 ^ 32 := hdi32
    lia
  obtain ⟨-, -, -, ew, hew⟩ := enter_spec' (by rw [args_size]; exact Nat.le_refl _) hkn hbpL hok.wf hAD hda' hruna
  have hspB : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hsay := hsa
  rw [← h14, ← h15] at hsay
  have hS := hsay.state
  have hB := hsay.arena
  have hT := hsay.tapp
  have hstk' : StackAt dd s.regs.rsp.toBitVec := by rw [hspB]; exact hstk
  have ⟨hsr, hsw⟩ := hstk'
  have hdfs : (x.st.decodeE f).isSome := by rw [hdf']; rfl
  obtain ⟨hf2, hfw, -⟩ := ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hok hdfs
  have hsl := ConLecheX86.F2.Prove.Store.MkApp.slot_facts2 hok (by lia)
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hlen : x.img.tapp.slots.length = x.img.tapp.n := hok.tapp.len
  have hpow : x.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
  simp only [EntryMem, goPC_pre, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15]
  have hdw : (x.st.decodeE w).isSome := by rw [hew]; rfl
  obtain ⟨-, hww, -⟩ := ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hok hdw
  xstep 5
  have hM := Behind.max_reg hax hsi hf32 hw32
  have hkey : s.regs.rsi.toBitVec + s.regs.rax.toBitVec * 1073741824#64 * 4#64 = pack f w := ConLecheX86.F2.Prove.Store.AppKey.key_mul hsi hax hf32 hw32
  have hAs : ((s.regs.rax.toBitVec * 1073741824#64) >>> 30).toNat = w := ConLecheX86.F2.Prove.Store.AppKey.arg_back hax hw32
  generalize BitVec.setWidth 64 (if (BitVec.setWidth 32 s.regs.rax.toBitVec).ult (BitVec.setWidth 32 s.regs.rsi.toBitVec) = true
    then BitVec.setWidth 32 s.regs.rsi.toBitVec else BitVec.setWidth 32 s.regs.rax.toBitVec) = M at hM ⊢
  generalize s.regs.rsi.toBitVec + s.regs.rax.toBitVec * 1073741824#64 * 4#64 = K at hkey ⊢
  generalize s.regs.rax.toBitVec * 1073741824#64 = A0 at hAs ⊢
  have hM3 : (M + 3#64).toNat = max f w + 3 := by rw [BitVec.toNat_add, hM]; simp only [BitVec.toNat_ofNat]; lia
  have htopn : x.img.top < 2 ^ 64 := by have h1 := hok.top; have h2 := hok.wf2.top_le; have h3 := hok.wf2.cap_le; lia
  xstep 3
  ·
    have hMt : M + 3#64 = BitVec.ofNat 64 x.img.top := by assumption
    have htop' : max f w + 3 = x.img.top := by
      have h := congrArg BitVec.toNat hMt
      rwa [hM3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htopn] at h
    rw [hMt]
    try simp only [ConLecheX86.F2.Prove.Store.MkApp.n_mk]
    refine exit_runs (fun m0 hm0 => ?_)
    xgoto hk hm0
    xstep 3
    generalize A0 >>> 30 = A1 at hAs ⊢
    have hA1 : A1.toNat < x.img.us.length := by rw [hAs]; lia
    refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp (ConLecheX86.F2.Prove.Walk.GoM.rd_unit_at (a := s.regs.r15.toBitVec) (C := A1) (by xent) hA1)
      (ConLecheX86.F2.Prove.Walk.GoM.acc_unit_at hB hA1 hws))) WrM.reg32 ?_
    xnorm
    xrun hk
    ·
      xend
      exact exh_out h14 h15 hdf (Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩) (by xdrop hm)
    ·
      have hroom : (BitVec.ofNat 64 (x.img.limit - 3)).ult (BitVec.ofNat 64 x.img.top) = false := by assumption
      have htop3 : x.img.top + 3 ≤ x.img.us.length := by
        have hlimw : x.img.limit = x.img.us.length := hok.limit.trans hok.arena.len.symm
        have hl := hok.wf2.top_le
        have hcp := hok.wf2.cap_le
        have h2 := hok.wf2.top_two
        have ht := hok.top
        have hli := hok.limit
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hroom
        lia
      have hTW : WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 x.img.top * 4#64) (4 * (x.img.us.length - x.img.top)) := by
        first
          | exact hsay.wr.unit (by rw [BitVec.toNat_ofNat]; lia) hok.floor (by lia) hws
          | (rw [h15]; exact hsay.wr.unit (by rw [BitVec.toNat_ofNat]; lia) hok.floor (by lia) hws)
      xrun hk
      have htopN : (BitVec.ofNat 64 x.img.top).toNat = x.img.top := by rw [BitVec.toNat_ofNat]; lia
      have hroom' : x.st.top + 3 ≤ x.st.cap := by rw [← hok.top, ← hok.arena.len]; exact htop3
      obtain ⟨st', hmk, hok'⟩ := hok.new_app hdfs hdw htop' hroom'
        (hdrApp5_ok hok.arena hdfs hdw) (hdrApp5_fvr _ _ _)
      have hgr := Grow2.new x.img f w (hdrApp5 (x.img.us.getD f 0) (x.img.us.getD w 0))
      obtain ⟨hwf', hxt, -⟩ := mkApp2_spec hok.wf hdf' hew hmk
      have hy' := hy0.step hok' (cal.keep.app hmk hok hok' hgr hvok) hy0.vacc hgr hwf' hxt
      have hax3 : (BitVec.ofNat 64 x.img.top).toNat = x.st.top := htopN.trans hok.top
      have hrr := go_app_run hv hf ha hrunf hruna hmk
      rw [← hax3] at hrr
      xend
      refine ret_out hdd ⟨st', _, x.vi, x.gen, x.ws, x.c48⟩ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hspB]) hdf
        ⟨hbx, hbp, h12, h13, h14, h15⟩
        (by first | exact hkept | exact Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩) hrr hy' ?_
      show m ⊨ _
      rw [hkey, pack_loU, pack_hiU hf32, hsi, hAs, htopN, ConLecheX86.F2.Prove.Store.MkApp.hdr3_fold,
        ConLecheX86.Prove.Store.ofNat_add_ofNat] at hm
      rw [show x.img.tapp.n = 2 ^ x.img.tapp.lg from rfl] at hm
      simp only [MidCells, newImg2, HotImg.n, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      rw [← hspB, ← h14, ← h15]
      xsep hm
  · have hne : max f w + 3 ≠ x.img.top := by
      intro h
      have h0 : (M + 3#64 == BitVec.ofNat 64 x.img.top) = false := by assumption
      have h1 : M + 3#64 = BitVec.ofNat 64 x.img.top := BitVec.eq_of_toNat_eq (by
        rw [hM3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htopn, h])
      rw [h1] at h0; simp at h0
    have hrd := Behind.behind_read hok hdfs hdw hne
    have hb64 : (M + 3#64).toNat + 1 + 1 < x.img.us.length := by rw [hM3]; lia
    have hb0 : (M + 3#64).toNat < x.img.us.length := by lia
    have hMl : M.toNat < x.img.us.length := by rw [hM]; lia
    refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (rd_two_next (a := s.regs.r15.toBitVec) (C := M + 3#64) (by xent) hb64) (acc_two_next hB hws hb64))
      (OpRdM.of_rm RdM.reg64) ?_
    xnorm
    xstep 1
    ·
      have hz : u64At x.img.us (BitVec.toNat (M + 3#64) + 1) = K := by assumption
      rw [hkey] at hz
      obtain ⟨h1, h2⟩ := pack_units hz hf32 hw32
      rw [hM3] at h1 h2
      have hyl : max f w < x.img.us.length := by lia
      refine exit_runs (fun m0 hm0 => ?_)
      xgoto hk hm0
      xstep 1
      refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (rd_tag_back (a := s.regs.r15.toBitVec) (C := M + 3#64) (by xent) hM3 hyl hws (by decide))
        (acc_tag_back hB hM3 hyl hws (by decide))) OpRdM.imm ?_
      xnorm
      xrun hk stops ["inst_rev_go_p__ebehk", "inst_rev_go_p__ebeho"]
      ·
        have hn5 : (BitVec.setWidth 8 (x.img.us.getD (max f w) 0#32) == 5#8) = false := by assumption
        simp only [beq_eq_false_iff_ne, ne_eq] at hn5
        have hn5' : ¬ (x.img.us.getD (max f w) 0#32).toNat % 256 = 5 := fun h => hn5 (Behind.tag_five.mpr h)
        refine exit_runs (fun m1 hm1 => ?_)
        xgoto hk hm1
        xstep 1
        refine wpS_movzx (RdM.mem AddrEq.base_idx_disp (rd_tag_back (a := s.regs.r15.toBitVec) (C := M + 3#64) (by xent) hM3 hyl hws (by decide))
          (acc_tag_back hB hM3 hyl hws (by decide))) WrM.reg32 ?_
        xnorm
        xrun hk stops ["inst_rev_go_p__ebehk"]
        ·
          have hr6 : (1#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (max f w) 0#32)) - 6#32) = true := by assumption
          rw [ConLecheX86.F2.Prove.Store.MkApp.tag_range6] at hr6
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hr6
          xcut (.app_et f a w)
          · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept⟩, hv, hkey, Behind.behind_miss hok hdfs hdw (fun h => by
              have h7 : 5 ≤ (x.img.us.getD (max f w) 0#32).toNat % 256 ∧ (x.img.us.getD (max f w) 0#32).toNat % 256 ≤ 7 := h.1
              lia), hw32,
              hrunf, hruna⟩
          · simp only [EntryMem, goPC_pre, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
            rw [← h14, ← h15]
            xsep hm
        ·
          have hr6 : (1#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (max f w) 0#32)) - 6#32) = false := by assumption
          rw [ConLecheX86.F2.Prove.Store.MkApp.tag_range6] at hr6
          simp only [Bool.not_eq_false', decide_eq_true_eq] at hr6
          have htag : 5 ≤ (x.img.us.getD (max f w) 0#32).toNat % 256 ∧ (x.img.us.getD (max f w) 0#32).toNat % 256 ≤ 7 := by lia
          refine exit_runs (fun m1 hm1 => ?_)
          xgoto hk hm1
          xstep 1
          refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (rd_tag_at (a := s.regs.r15.toBitVec) (C := M + 3#64) (by xent) hb0) (acc_tag_at hB hb0 hws)) OpRdM.imm ?_
          xnorm
          xrun hk
          ·
            have hr : (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat (M + 3#64)) 0#32) == 5#8) = false := by assumption
            rw [hM3] at hr
            simp only [beq_eq_false_iff_ne, ne_eq] at hr
            xcut (.app_et f a w)
            · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept⟩, hv, hkey, Behind.behind_miss hok hdfs hdw (fun h => hr (Behind.tag_five.mpr h.2.1)), hw32,
                hrunf, hruna⟩
            · simp only [EntryMem, goPC_pre, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
              rw [← h14, ← h15]
              xsep hm
          ·
            have hr5 : BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat (M + 3#64)) 0#32) = 5#8 := by assumption
            rw [hM3] at hr5
            have hmk := Behind.behind_hit hok hdfs hdw hne htag (Behind.tag_five.mp hr5) h1 h2
            have hax3 : (M + 3#64).toNat = max f w + 3 := hM3
            have hrr := go_app_run hv hf ha hrunf hruna hmk
            rw [← hax3] at hrr
            xend
            refine ret_out hdd (Mid.of x) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hspB]) hdf
              ⟨hbx, hbp, h12, h13, h14, h15⟩ (Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩) hrr hy0 ?_
            show m ⊨ _
            simp only [MidCells, Mid.of, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
            rw [← hspB, ← h14, ← h15]
            xsep hm
      ·
        have hy5 : BitVec.setWidth 8 (x.img.us.getD (max f w) 0#32) = 5#8 := by assumption
        have hy5' := Behind.tag_five.mp hy5
        have htag : 5 ≤ (x.img.us.getD (max f w) 0#32).toNat % 256 ∧ (x.img.us.getD (max f w) 0#32).toNat % 256 ≤ 7 := by lia
        refine exit_runs (fun m1 hm1 => ?_)
        xgoto hk hm1
        xstep 1
        refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (rd_tag_at (a := s.regs.r15.toBitVec) (C := M + 3#64) (by xent) hb0) (acc_tag_at hB hb0 hws)) OpRdM.imm ?_
        xnorm
        xrun hk
        ·
          have hr : (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat (M + 3#64)) 0#32) == 5#8) = false := by assumption
          rw [hM3] at hr
          simp only [beq_eq_false_iff_ne, ne_eq] at hr
          xcut (.app_et f a w)
          · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept⟩, hv, hkey, Behind.behind_miss hok hdfs hdw (fun h => hr (Behind.tag_five.mpr h.2.1)), hw32,
              hrunf, hruna⟩
          · simp only [EntryMem, goPC_pre, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
            rw [← h14, ← h15]
            xsep hm
        ·
          have hr5 : BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat (M + 3#64)) 0#32) = 5#8 := by assumption
          rw [hM3] at hr5
          have hmk := Behind.behind_hit hok hdfs hdw hne htag (Behind.tag_five.mp hr5) h1 h2
          have hax3 : (M + 3#64).toNat = max f w + 3 := hM3
          have hrr := go_app_run hv hf ha hrunf hruna hmk
          rw [← hax3] at hrr
          xend
          refine ret_out hdd (Mid.of x) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hspB]) hdf
            ⟨hbx, hbp, h12, h13, h14, h15⟩ (Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩) hrr hy0 ?_
          show m ⊨ _
          simp only [MidCells, Mid.of, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
          rw [← hspB, ← h14, ← h15]
          xsep hm
    ·
      have hz : (u64At x.img.us (BitVec.toNat (M + 3#64) + 1) == K) = false := by assumption
      have hna := app_notApp_of_u64 hkey hf32 hw32 hz
      xrun hk
      xcut (.app_et f a w)
      · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept⟩, hv, hkey, Behind.behind_miss hok hdfs hdw (fun h => hna ?_),
          hw32, hrunf, hruna⟩
        rw [hM3]; exact h.2.2
      · simp only [EntryMem, goPC_pre, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
        rw [← h14, ← h15]
        xsep hm

end ConLecheX86.F2.Prove.Walk.GoP
