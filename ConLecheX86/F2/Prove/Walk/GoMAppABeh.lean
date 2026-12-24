import ConLecheX86.F2.Prove.Walk.GoMAppALem

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoM

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

variable [XHost]

open ConLecheX86.F2.Prove.Store (Behind.behind_none Behind.behind_read Behind.behind_hit Behind.behind_miss Behind.max_reg Behind.unit_back Behind.tag_five)

set_option maxHeartbeats 16000000 in
/-- The region `appA` when the arena goes on behind the younger child. -/
theorem r_appA_behind {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_m k) {V : Tables2}
    {dm dd : Nat} (cal : CalleesM V dm)
    (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (c : St V) (f' a' : Nat)
    (hne : max f' a' + 3 ≠ c.img.top) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.appA c f' a') := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hbx, hax, hcont, hf', ha', hc⟩ := hpre
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hsi1, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, hr13x, -⟩ :=
    id hargs
  simp only at hdi32 hdec hsi1 hcut hrsp hsa hva hwW
  have hlo13 : BitVec.setWidth 32 s.regs.r13.toBitVec = x.gen := by
    rw [h13, show t.regs.r13.toBitVec = BitVec.setWidth 64 x.gen from hr13x rfl]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    have := x.gen.isLt
    lia
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; lia
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hf2, hfw, hf32⟩ := MkApp.kid_facts2 hc.ok hf'
  obtain ⟨ha2, haw, ha32⟩ := MkApp.kid_facts2 hc.ok ha'
  have hsa' := hsa.of_grow hc.grow
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa'.state
  have hB : RdOK s.regs.r15.toBitVec (4 * c.img.us.length) := by rw [h15]; exact hsa'.arena
  have hws : c.img.us.length ≤ 2 ^ 32 := hc.ok.arena.len ▸ hc.ok.wf2.cap_le
  have hpow : c.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hc.ok.tapp.lg_le
  have hrd : RdOK s.regs.rsp.toBitVec 32 := by
    have := StackOK.rd hstk hdd (j := 24) (n := 32) (by lia) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by rw [hsp]] at this
  have e24 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec := hsp.symm
  have e16 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsls := slotOf_lt (keyOf x t)
  have hAw : aWords = 2097152 := rfl
  have hKs : kSlots = 65536 := rfl
  have hJ : 2 * slotOf (keyOf x t) + 1 < c.ws.length := by
    rw [hc.wlen]; simp only [aWords, kWords, kSlots] at hsls ⊢; lia
  have hW : 16 * slotOf (keyOf x t) + 16 < 2 ^ 64 := by simp only [kSlots] at hsls; lia
  obtain ⟨Y, hY, hYe⟩ : ∃ Y : BitVec 64, Y.toNat = 16 * slotOf (keyOf x t) ∧ slotAddr x t = x.wbase + Y :=
    ⟨BitVec.ofNat 64 (16 * slotOf (keyOf x t)), by rw [BitVec.toNat_ofNat]; lia, rfl⟩
  have ho0 : (x.wbase + Y - x.wbase).toNat = 16 * slotOf (keyOf x t) := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have ho8 : (x.wbase + Y + 8#64 - x.wbase).toNat = 16 * slotOf (keyOf x t) + 8 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have ho12 : (x.wbase + Y + 12#64 - x.wbase).toNat = 16 * slotOf (keyOf x t) + 12 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have i0 : Y.toNat / 8 = 2 * slotOf (keyOf x t) := by lia
  have i8 : (Y.toNat + 8) / 8 = 2 * slotOf (keyOf x t) + 1 := by lia
  have i12 : (Y.toNat + 12) / 8 = 2 * slotOf (keyOf x t) + 1 := by lia
  have r8 : (Y.toNat + 8) % 8 = 0 := by lia
  have r12 : (Y.toNat + 12) % 8 = 4 := by lia
  simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [e24, e16, e8, e0, ← h14, ← h15, hYe]
  xstep 6
  have hM := Behind.max_reg hax hbx hf32 ha32
  have hkey : s.regs.rax.toBitVec <<< 32 + s.regs.rbx.toBitVec = pack f' a' := ConLecheX86.F2.Prove.Walk.GoM.key_lea hbx hax hf32 ha32
  have hAs : (s.regs.rax.toBitVec <<< 32 >>> 32).toNat = a' := by
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, hax, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; lia
  generalize BitVec.setWidth 64 (if (BitVec.setWidth 32 s.regs.rax.toBitVec).ult (BitVec.setWidth 32 s.regs.rbx.toBitVec) = true
    then BitVec.setWidth 32 s.regs.rbx.toBitVec else BitVec.setWidth 32 s.regs.rax.toBitVec) = M at hM ⊢
  generalize s.regs.rax.toBitVec <<< 32 + s.regs.rbx.toBitVec = K at hkey ⊢
  generalize s.regs.rax.toBitVec <<< 32 = A0 at hAs ⊢
  have hM3 : (M + 3#64).toNat = max f' a' + 3 := by rw [BitVec.toNat_add, hM]; simp only [BitVec.toNat_ofNat]; lia
  have htopn : c.img.top < 2 ^ 64 := by have h1 := hc.ok.top; have h2 := hc.ok.wf2.top_le; have h3 := hc.ok.wf2.cap_le; lia
  xstep 3
  · exfalso
    have hMt : M + 3#64 = BitVec.ofNat 64 c.img.top := by assumption
    have h := congrArg BitVec.toNat hMt
    rw [hM3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htopn] at h
    exact absurd h hne
  · have hrdb := Behind.behind_read hc.ok hf' ha' hne
    have hb64 : (M + 3#64).toNat + 1 + 1 < c.img.us.length := by rw [hM3]; lia
    have hb0 : (M + 3#64).toNat < c.img.us.length := by lia
    have hMl : M.toNat < c.img.us.length := by rw [hM]; lia
    refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (rd_two_next (a := s.regs.r15.toBitVec) (C := M + 3#64) (by xent) hb64) (acc_two_next hB hws hb64))
      (OpRdM.of_rm RdM.reg64) ?_
    xnorm
    xstep 1
    ·
      have hz : u64At c.img.us (BitVec.toNat (M + 3#64) + 1) = K := by assumption
      obtain ⟨h1, h2⟩ := app_hit_units hkey hf32 ha32 hz
      rw [hM3] at h1 h2
      have hyl : max f' a' < c.img.us.length := by lia
      refine exit_runs (fun m0 hm0 => ?_)
      xgoto hk hm0
      xstep 1
      refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (rd_tag_back (a := s.regs.r15.toBitVec) (C := M + 3#64) (by xent) hM3 hyl hws (by decide))
        (acc_tag_back hB hM3 hyl hws (by decide))) OpRdM.imm ?_
      xnorm
      xrun hk stops ["inst_rev_go_m__nbehk", "inst_rev_go_m__nbeho"]
      ·
        have hn5 : (BitVec.setWidth 8 (c.img.us.getD (max f' a') 0#32) == 5#8) = false := by assumption
        simp only [beq_eq_false_iff_ne, ne_eq] at hn5
        have hn5' : ¬ (c.img.us.getD (max f' a') 0#32).toNat % 256 = 5 := fun h => hn5 (Behind.tag_five.mpr h)
        refine exit_runs (fun m1 hm1 => ?_)
        xgoto hk hm1
        xstep 1
        refine wpS_movzx (RdM.mem AddrEq.base_idx_disp (rd_tag_back (a := s.regs.r15.toBitVec) (C := M + 3#64) (by xent) hM3 hyl hws (by decide))
          (acc_tag_back hB hM3 hyl hws (by decide))) WrM.reg32 ?_
        xnorm
        xrun hk stops ["inst_rev_go_m__nbehk"]
        ·
          have hr6 : (1#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (c.img.us.getD (max f' a') 0#32)) - 6#32) = true := by assumption
          rw [MkApp.tag_range6] at hr6
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hr6
          xcut (.appT c f' a')
          · exact ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hkey, Behind.behind_miss hc.ok hf' ha' (fun h => by
              have h7 : 5 ≤ (c.img.us.getD (max f' a') 0#32).toNat % 256 ∧ (c.img.us.getD (max f' a') 0#32).toNat % 256 ≤ 7 := h.1
              lia), hcont, hf', ha', hc⟩
          · rw [← e0, ← e16, ← e8, ← e24, h14, h15, ← hYe] at hm
            simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
            xsep hm
        ·
          have hr6 : (1#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (c.img.us.getD (max f' a') 0#32)) - 6#32) = false := by assumption
          rw [MkApp.tag_range6] at hr6
          simp only [Bool.not_eq_false', decide_eq_true_eq] at hr6
          have htag : 5 ≤ (c.img.us.getD (max f' a') 0#32).toNat % 256 ∧ (c.img.us.getD (max f' a') 0#32).toNat % 256 ≤ 7 := by lia
          refine exit_runs (fun m1 hm1 => ?_)
          xgoto hk hm1
          xstep 1
          refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (rd_tag_at (a := s.regs.r15.toBitVec) (C := M + 3#64) (by xent) hb0) (acc_tag_at hB hb0 hws)) OpRdM.imm ?_
          xnorm
          xrun hk
          ·
            have hr : (BitVec.setWidth 8 (c.img.us.getD (BitVec.toNat (M + 3#64)) 0#32) == 5#8) = false := by assumption
            rw [hM3] at hr
            simp only [beq_eq_false_iff_ne, ne_eq] at hr
            xcut (.appT c f' a')
            · exact ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hkey, Behind.behind_miss hc.ok hf' ha' (fun h => hr (Behind.tag_five.mpr h.2.1)), hcont, hf', ha', hc⟩
            · rw [← e0, ← e16, ← e8, ← e24, h14, h15, ← hYe] at hm
              simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
              xsep hm
          ·
            have hr5 : BitVec.setWidth 8 (c.img.us.getD (BitVec.toNat (M + 3#64)) 0#32) = 5#8 := by assumption
            rw [hM3] at hr5
            have hmk := Behind.behind_hit hc.ok hf' ha' hne htag (Behind.tag_five.mp hr5) h1 h2
            xend
            refine put_end (t := t) hargs hdd (by lia) c (BitVec.setWidth 32 (M + 3#64))
              (by rw [BitVec.toNat_setWidth, hM3]; exact Nat.mod_eq_of_lt (by lia))
              (by show s.regs.rsp.toBitVec + 32#64 = _; rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf ⟨rfl, hbp, h12, h13, h14, h15⟩
              (Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩)
              (by show (BitVec.setWidth 64 (BitVec.setWidth 32 (M + 3#64))).toNat = _
                  simp only [BitVec.toNat_setWidth, hM3]; lia) (hcont _ _ hmk) hc ?_
            rw [i0, i8, i12, r8, r12, hlo13, ← e0, ← e16, ← e8, ← e24, h14, h15, ← hYe] at hm
            simp only [cellsAt, St.put, wPut, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
            xsep hm
      ·
        have hy5 : BitVec.setWidth 8 (c.img.us.getD (max f' a') 0#32) = 5#8 := by assumption
        have hy5' := Behind.tag_five.mp hy5
        have htag : 5 ≤ (c.img.us.getD (max f' a') 0#32).toNat % 256 ∧ (c.img.us.getD (max f' a') 0#32).toNat % 256 ≤ 7 := by lia
        refine exit_runs (fun m1 hm1 => ?_)
        xgoto hk hm1
        xstep 1
        refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (rd_tag_at (a := s.regs.r15.toBitVec) (C := M + 3#64) (by xent) hb0) (acc_tag_at hB hb0 hws)) OpRdM.imm ?_
        xnorm
        xrun hk
        ·
          have hr : (BitVec.setWidth 8 (c.img.us.getD (BitVec.toNat (M + 3#64)) 0#32) == 5#8) = false := by assumption
          rw [hM3] at hr
          simp only [beq_eq_false_iff_ne, ne_eq] at hr
          xcut (.appT c f' a')
          · exact ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hkey, Behind.behind_miss hc.ok hf' ha' (fun h => hr (Behind.tag_five.mpr h.2.1)), hcont, hf', ha', hc⟩
          · rw [← e0, ← e16, ← e8, ← e24, h14, h15, ← hYe] at hm
            simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
            xsep hm
        ·
          have hr5 : BitVec.setWidth 8 (c.img.us.getD (BitVec.toNat (M + 3#64)) 0#32) = 5#8 := by assumption
          rw [hM3] at hr5
          have hmk := Behind.behind_hit hc.ok hf' ha' hne htag (Behind.tag_five.mp hr5) h1 h2
          xend
          refine put_end (t := t) hargs hdd (by lia) c (BitVec.setWidth 32 (M + 3#64))
            (by rw [BitVec.toNat_setWidth, hM3]; exact Nat.mod_eq_of_lt (by lia))
            (by show s.regs.rsp.toBitVec + 32#64 = _; rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf ⟨rfl, hbp, h12, h13, h14, h15⟩
            (Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩)
            (by show (BitVec.setWidth 64 (BitVec.setWidth 32 (M + 3#64))).toNat = _
                simp only [BitVec.toNat_setWidth, hM3]; lia) (hcont _ _ hmk) hc ?_
          rw [i0, i8, i12, r8, r12, hlo13, ← e0, ← e16, ← e8, ← e24, h14, h15, ← hYe] at hm
          simp only [cellsAt, St.put, wPut, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
          xsep hm
    ·
      have hz : (u64At c.img.us (BitVec.toNat (M + 3#64) + 1) == K) = false := by assumption
      have hna := app_notApp hkey hf32 hz
      xrun hk
      xcut (.appT c f' a')
      · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hkey, Behind.behind_miss hc.ok hf' ha' (fun h => hna ?_),
          hcont, hf', ha', hc⟩
        rw [hM3]; exact h.2.2
      · rw [← e0, ← e16, ← e8, ← e24, h14, h15, ← hYe] at hm
        simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
        xsep hm

end ConLecheX86.F2.Prove.Walk.GoM
