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
theorem r_app_a {k : Nat} (hk : XInfixAt code_inst_rev_go_p k) {V : Tables2} {dm dd : Nat} (cal : CalleesM V dm)
    (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goPC V dm dd).args x t.noMem) (hacc : (goPC V dm dd).acc x t.noMem)
    (hstk : StackOK dd t) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdd : dd < 2 ^ 64) (f a f' : Nat)
    (y : Mid V) :
    (cuts V dm dd x R ra t).Region ((goPC V dm dd).Outcome dd x R ra t) (.app_a f a f' y) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hbx, hv, hy, ⟨st1, hrun1, hrun2⟩, hf32', hax32,
    hdf''⟩ := hpre
  obtain ⟨w, hax⟩ : ∃ w, s.regs.rax.toBitVec.toNat = w := ⟨_, rfl⟩
  rw [hax] at hrun2 hax32
  dsimp only [goPC, goMC] at hargs hacc
  obtain ⟨⟨hok, hvok, hAD, hkn, -, -, htop, -, hdec, hbpL, hcut, hwl, hwb, -, hmi2, hsl, hlim, hrsp, -⟩, hfit, hcl⟩ := hargs
  obtain ⟨hsa, hva, hwT, hrA⟩ := hacc
  obtain ⟨hfd, hfs⟩ := hcl.floor hok hdec
  obtain ⟨hf, ha, ef, ea, hdf', hda', -⟩ := app_kids hok.wf hv hdec
  simp only [Handle] at hf ha
  have hE1 := enter_spec' (by rw [args_size]; exact Nat.le_refl _) hkn hbpL hok.wf hAD hdf' hrun1
  obtain ⟨-, -, -, ea', hea'⟩ := enter_spec' (by rw [args_size]; exact Nat.le_refl _) hkn hbpL hE1.1 hE1.2.2.1
    (decodeE_ext hE1.2.1 hda') hrun2
  have hsay := StoreAcc2.of_grow hsa hy.grow
  rw [← h14, ← h15] at hsay
  have hy0 := hy
  rw [← h14] at hy
  have hS := hsay.state
  have hB := hsay.arena
  have hT := hsay.tapp
  have hsp' : s.regs.rsp.toBitVec.toNat + 8 = t.regs.rsp.toBitVec.toNat := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  obtain ⟨hf2, hfw, -⟩ := ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hy.ok hdf''
  have hsl := ConLecheX86.F2.Prove.Store.MkApp.slot_facts2 hy.ok (by lia)
  have hws : y.img.us.length ≤ 2 ^ 32 := hy.ok.arena.len ▸ hy.ok.wf2.cap_le
  have hlen : y.img.tapp.slots.length = y.img.tapp.n := hy.ok.tapp.len
  have hpow : y.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hy.ok.tapp.lg_le
  have hrd : RdOK s.regs.rsp.toBitVec 16 := by
    have := StackOK.rd hstk hdd (j := 8) (n := 16) (by lia) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  obtain ⟨ef'', hef''⟩ := Option.isSome_iff_exists.1 hdf''
  have h8 : 8 ≤ dd := by lia
  simp only [AppMem, MidCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  have hdw : (y.st.decodeE w).isSome := by rw [hea']; rfl
  obtain ⟨-, hww, -⟩ := ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hy.ok hdw
  xstep 5
  have hM := Behind.max_reg hax hbx hf32' hax32
  have hkey : s.regs.rbx.toBitVec + s.regs.rax.toBitVec * 1073741824#64 * 4#64 = pack f' w := ConLecheX86.F2.Prove.Store.AppKey.key_mul hbx hax hf32' hax32
  have hAs : ((s.regs.rax.toBitVec * 1073741824#64) >>> 30).toNat = w := ConLecheX86.F2.Prove.Store.AppKey.arg_back hax hax32
  generalize BitVec.setWidth 64 (if (BitVec.setWidth 32 s.regs.rax.toBitVec).ult (BitVec.setWidth 32 s.regs.rbx.toBitVec) = true
    then BitVec.setWidth 32 s.regs.rbx.toBitVec else BitVec.setWidth 32 s.regs.rax.toBitVec) = M at hM ⊢
  generalize s.regs.rbx.toBitVec + s.regs.rax.toBitVec * 1073741824#64 * 4#64 = K at hkey ⊢
  generalize s.regs.rax.toBitVec * 1073741824#64 = A0 at hAs ⊢
  have hM3 : (M + 3#64).toNat = max f' w + 3 := by rw [BitVec.toNat_add, hM]; simp only [BitVec.toNat_ofNat]; lia
  have htopn : y.img.top < 2 ^ 64 := by have h1 := hy.ok.top; have h2 := hy.ok.wf2.top_le; have h3 := hy.ok.wf2.cap_le; lia
  xstep 3
  ·
    have hMt : M + 3#64 = BitVec.ofNat 64 y.img.top := by assumption
    have htop' : max f' w + 3 = y.img.top := by
      have h := congrArg BitVec.toNat hMt
      rwa [hM3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htopn] at h
    rw [hMt]
    try simp only [ConLecheX86.F2.Prove.Store.MkApp.n_mk]
    refine exit_runs (fun m0 hm0 => ?_)
    xgoto hk hm0
    xstep 3
    generalize A0 >>> 30 = A1 at hAs ⊢
    have hA1 : A1.toNat < y.img.us.length := by rw [hAs]; lia
    refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp (ConLecheX86.F2.Prove.Walk.GoM.rd_unit_at (a := s.regs.r15.toBitVec) (C := A1) (by xent) hA1)
      (ConLecheX86.F2.Prove.Walk.GoM.acc_unit_at hB hA1 hws))) WrM.reg32 ?_
    xnorm
    xrun hk
    ·
      xend
      exact exh_out h14 h15 hdf (Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩) (by xdrop hm)
    ·
      have hroom : (BitVec.ofNat 64 (y.img.limit - 3)).ult (BitVec.ofNat 64 y.img.top) = false := by assumption
      have htop3 : y.img.top + 3 ≤ y.img.us.length := by
        have hlimw : y.img.limit = y.img.us.length := hy.ok.limit.trans hy.ok.arena.len.symm
        have hl := hy.ok.wf2.top_le
        have hcp := hy.ok.wf2.cap_le
        have h2 := hy.ok.wf2.top_two
        have ht := hy.ok.top
        have hli := hy.ok.limit
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hroom
        lia
      have hTW : WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 y.img.top * 4#64) (4 * (y.img.us.length - y.img.top)) := by
        first
          | exact hsay.wr.unit (by rw [BitVec.toNat_ofNat]; lia) hy.ok.floor (by lia) hws
          | (rw [h15]; exact hsay.wr.unit (by rw [BitVec.toNat_ofNat]; lia) hy.ok.floor (by lia) hws)
      xrun hk
      have htopN : (BitVec.ofNat 64 y.img.top).toNat = y.img.top := by rw [BitVec.toNat_ofNat]; lia
      have hroom' : y.st.top + 3 ≤ y.st.cap := by rw [← hy.ok.top, ← hy.ok.arena.len]; exact htop3
      obtain ⟨st', hmk, hok'⟩ := hy.ok.new_app hdf'' hdw htop' hroom'
        (hdrApp5_ok hy.ok.arena hdf'' hdw) (hdrApp5_fvr _ _ _)
      have hgr := Grow2.new y.img f' w (hdrApp5 (y.img.us.getD f' 0) (y.img.us.getD w 0))
      obtain ⟨hwf', hxt, -⟩ := mkApp2_spec hy.ok.wf hef'' hea' hmk
      have hy' := hy0.step hok' (cal.keep.app hmk hy.ok hok' hgr hy.vok) hy0.vacc hgr hwf' hxt
      have hax3 : (BitVec.ofNat 64 y.img.top).toNat = y.st.top := htopN.trans hy.ok.top
      have hrr := go_app_run hv hf ha hrun1 hrun2 hmk
      rw [← hax3] at hrr
      xend
      refine ret_app (c := t.regs.rbx.toBitVec) hdd h8 ⟨st', _, y.vi, y.gen, y.ws, y.c48⟩ hsp
        (by show s.regs.rsp.toBitVec + 16#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf
        ⟨rfl, hbp, h12, h13, h14, h15⟩ (Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩) hrr hy' ?_
      show m ⊨ _
      rw [hkey, pack_loU, pack_hiU hf32', hbx, hAs, htopN, ConLecheX86.F2.Prove.Store.MkApp.hdr3_fold,
        ConLecheX86.Prove.Store.ofNat_add_ofNat] at hm
      rw [show y.img.tapp.n = 2 ^ y.img.tapp.lg from rfl] at hm
      simp only [MidCells, newImg2, HotImg.n, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      rw [← h14, ← h15]
      xsep hm
  · have hne : max f' w + 3 ≠ y.img.top := by
      intro h
      have h0 : (M + 3#64 == BitVec.ofNat 64 y.img.top) = false := by assumption
      have h1 : M + 3#64 = BitVec.ofNat 64 y.img.top := BitVec.eq_of_toNat_eq (by
        rw [hM3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htopn, h])
      rw [h1] at h0; simp at h0
    have hrd := Behind.behind_read hy.ok hdf'' hdw hne
    have hb64 : (M + 3#64).toNat + 1 + 1 < y.img.us.length := by rw [hM3]; lia
    have hb0 : (M + 3#64).toNat < y.img.us.length := by lia
    have hMl : M.toNat < y.img.us.length := by rw [hM]; lia
    refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (rd_two_next (a := s.regs.r15.toBitVec) (C := M + 3#64) (by xent) hb64) (acc_two_next hB hws hb64))
      (OpRdM.of_rm RdM.reg64) ?_
    xnorm
    xstep 1
    ·
      have hz : u64At y.img.us (BitVec.toNat (M + 3#64) + 1) = K := by assumption
      rw [hkey] at hz
      obtain ⟨h1, h2⟩ := pack_units hz hf32' hax32
      rw [hM3] at h1 h2
      have hyl : max f' w < y.img.us.length := by lia
      refine exit_runs (fun m0 hm0 => ?_)
      xgoto hk hm0
      xstep 1
      refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (rd_tag_back (a := s.regs.r15.toBitVec) (C := M + 3#64) (by xent) hM3 hyl hws (by decide))
        (acc_tag_back hB hM3 hyl hws (by decide))) OpRdM.imm ?_
      xnorm
      xrun hk stops ["inst_rev_go_p__nbehk", "inst_rev_go_p__nbeho"]
      ·
        have hn5 : (BitVec.setWidth 8 (y.img.us.getD (max f' w) 0#32) == 5#8) = false := by assumption
        simp only [beq_eq_false_iff_ne, ne_eq] at hn5
        have hn5' : ¬ (y.img.us.getD (max f' w) 0#32).toNat % 256 = 5 := fun h => hn5 (Behind.tag_five.mpr h)
        refine exit_runs (fun m1 hm1 => ?_)
        xgoto hk hm1
        xstep 1
        refine wpS_movzx (RdM.mem AddrEq.base_idx_disp (rd_tag_back (a := s.regs.r15.toBitVec) (C := M + 3#64) (by xent) hM3 hyl hws (by decide))
          (acc_tag_back hB hM3 hyl hws (by decide))) WrM.reg32 ?_
        xnorm
        xrun hk stops ["inst_rev_go_p__nbehk"]
        ·
          have hr6 : (1#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (y.img.us.getD (max f' w) 0#32)) - 6#32) = true := by assumption
          rw [ConLecheX86.F2.Prove.Store.MkApp.tag_range6] at hr6
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hr6
          xcut (.app_t f a f' w y)
          · exact ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hkey, Behind.behind_miss hy.ok hdf'' hdw (fun h => by
              have h7 : 5 ≤ (y.img.us.getD (max f' w) 0#32).toNat % 256 ∧ (y.img.us.getD (max f' w) 0#32).toNat % 256 ≤ 7 := h.1
              lia), hv, hy0,
              ⟨st1, hrun1, hrun2⟩, hf32', hax32, hdf''⟩
          · simp only [AppMem, MidCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
            xsep hm
        ·
          have hr6 : (1#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (y.img.us.getD (max f' w) 0#32)) - 6#32) = false := by assumption
          rw [ConLecheX86.F2.Prove.Store.MkApp.tag_range6] at hr6
          simp only [Bool.not_eq_false', decide_eq_true_eq] at hr6
          have htag : 5 ≤ (y.img.us.getD (max f' w) 0#32).toNat % 256 ∧ (y.img.us.getD (max f' w) 0#32).toNat % 256 ≤ 7 := by lia
          refine exit_runs (fun m1 hm1 => ?_)
          xgoto hk hm1
          xstep 1
          refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (rd_tag_at (a := s.regs.r15.toBitVec) (C := M + 3#64) (by xent) hb0) (acc_tag_at hB hb0 hws)) OpRdM.imm ?_
          xnorm
          xrun hk
          ·
            have hr : (BitVec.setWidth 8 (y.img.us.getD (BitVec.toNat (M + 3#64)) 0#32) == 5#8) = false := by assumption
            rw [hM3] at hr
            simp only [beq_eq_false_iff_ne, ne_eq] at hr
            xcut (.app_t f a f' w y)
            · exact ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hkey, Behind.behind_miss hy.ok hdf'' hdw (fun h => hr (Behind.tag_five.mpr h.2.1)), hv, hy0,
                ⟨st1, hrun1, hrun2⟩, hf32', hax32, hdf''⟩
            · simp only [AppMem, MidCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
              xsep hm
          ·
            have hr5 : BitVec.setWidth 8 (y.img.us.getD (BitVec.toNat (M + 3#64)) 0#32) = 5#8 := by assumption
            rw [hM3] at hr5
            have hmk := Behind.behind_hit hy.ok hdf'' hdw hne htag (Behind.tag_five.mp hr5) h1 h2
            have hax3 : (M + 3#64).toNat = max f' w + 3 := hM3
            have hrr := go_app_run hv hf ha hrun1 hrun2 hmk
            rw [← hax3] at hrr
            xend
            refine ret_app (c := t.regs.rbx.toBitVec) hdd h8 y hsp
              (by show s.regs.rsp.toBitVec + 16#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf
              ⟨rfl, hbp, h12, h13, h14, h15⟩ (Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩) hrr hy0 ?_
            show m ⊨ _
            simp only [MidCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
            rw [← h14, ← h15]
            xsep hm
      ·
        have hy5 : BitVec.setWidth 8 (y.img.us.getD (max f' w) 0#32) = 5#8 := by assumption
        have hy5' := Behind.tag_five.mp hy5
        have htag : 5 ≤ (y.img.us.getD (max f' w) 0#32).toNat % 256 ∧ (y.img.us.getD (max f' w) 0#32).toNat % 256 ≤ 7 := by lia
        refine exit_runs (fun m1 hm1 => ?_)
        xgoto hk hm1
        xstep 1
        refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (rd_tag_at (a := s.regs.r15.toBitVec) (C := M + 3#64) (by xent) hb0) (acc_tag_at hB hb0 hws)) OpRdM.imm ?_
        xnorm
        xrun hk
        ·
          have hr : (BitVec.setWidth 8 (y.img.us.getD (BitVec.toNat (M + 3#64)) 0#32) == 5#8) = false := by assumption
          rw [hM3] at hr
          simp only [beq_eq_false_iff_ne, ne_eq] at hr
          xcut (.app_t f a f' w y)
          · exact ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hkey, Behind.behind_miss hy.ok hdf'' hdw (fun h => hr (Behind.tag_five.mpr h.2.1)), hv, hy0,
              ⟨st1, hrun1, hrun2⟩, hf32', hax32, hdf''⟩
          · simp only [AppMem, MidCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
            xsep hm
        ·
          have hr5 : BitVec.setWidth 8 (y.img.us.getD (BitVec.toNat (M + 3#64)) 0#32) = 5#8 := by assumption
          rw [hM3] at hr5
          have hmk := Behind.behind_hit hy.ok hdf'' hdw hne htag (Behind.tag_five.mp hr5) h1 h2
          have hax3 : (M + 3#64).toNat = max f' w + 3 := hM3
          have hrr := go_app_run hv hf ha hrun1 hrun2 hmk
          rw [← hax3] at hrr
          xend
          refine ret_app (c := t.regs.rbx.toBitVec) hdd h8 y hsp
            (by show s.regs.rsp.toBitVec + 16#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf
            ⟨rfl, hbp, h12, h13, h14, h15⟩ (Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩) hrr hy0 ?_
          show m ⊨ _
          simp only [MidCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
          rw [← h14, ← h15]
          xsep hm
    ·
      have hz : (u64At y.img.us (BitVec.toNat (M + 3#64) + 1) == K) = false := by assumption
      have hna := app_notApp_of_u64 hkey hf32' hax32 hz
      xrun hk
      xcut (.app_t f a f' w y)
      · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hkey, Behind.behind_miss hy.ok hdf'' hdw (fun h => hna ?_), hv, hy0, ⟨st1, hrun1, hrun2⟩,
            hf32', hax32, hdf''⟩
        rw [hM3]; exact h.2.2
      · simp only [AppMem, MidCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
        xsep hm

end ConLecheX86.F2.Prove.Walk.GoP
