import ConLecheX86.F2.Prove.Walk.WnGAppA
import ConLecheX86.F2.Prove.Store.AppKey
import ConLecheX86.F2.Prove.Walk.WasNDefs
import ConLecheX86.F2.Prove.Walk.WnRule
import ConLecheX86.Hand.Memo.TagByte
import ConLecheX86.F2.Prove.Walk.WasNBase
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.Walk.GoCode
import ConLecheX86.F2.Prove.Walk.WasNCuts
import ConLecheX86.F2.Prove.Walk.GoMemoLemmas
import ConLecheX86.F2.Prove.Walk.GoModel
import ConLecheX86.F2.Prove.Walk.InstRevStable
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Prove.Walk.LbrApp
import ConLecheX86.F2.Prove.Walk.GoMAppALem
import ConLecheX86.F2.Prove.Store.Behind
import ConLecheX86.F2.Prove.Store.MkApp2Tags
import ConLecheX86.F2.Prove.Walk.WasNOut
import ConLecheX86.Hand.F2.HdrMask5
import ConLecheX86.F2.Prove.Walk.WnWasCode
import ConLecheX86.F2.Prove.Walk.WasNWay
open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN.Was
open ConLecheX86.F2.Prove.Walk.Wn (IsPlace NumSt NumOK NInvQ Bnd FitsQ OldOK NumCells numW keyN slotN nPut nKey nRes wnWords wnSlots oWn)
open ConLecheX86.F2.Prove.Walk.GoM (any_absorb app_hit_units app_notApp fold3 frame3 stack_kid swk_call3 Kept.trans')

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

variable [XHost]

/-- **The end of a visit that writes its slot itself**: the frame popped, the slot of the visit holds the key, the generation and the result. -/
theorem put_end {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hpl : IsPlace x.pl) (hargs : (goMC V dm true dd).args x t.noMem) (hdd : dd < 2 ^ 64) (h24 : 24 ≤ dd) (c : St V) {r : Nat} (res : BitVec 32)
    (hres : res.toNat = r) (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hax : st.regs.rax.toBitVec.toNat = r)
    (hrun : Run x t.noMem r c.st) (hc : StOK x t.regs.r14.toBitVec c)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t) ∗
      ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        memRegion (t.regs.rsp.toBitVec - 24#64 - BitVec.ofNat 64 (dd - 24)) (dd - 24)) ∗
      (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec (St.put x t c res) ∗ R))) :
    Post V dm dd x R ra t ⟨st, ra⟩ := by
  refine go_ret (v := ra.toBitVec) hdd (St.put x t c res) hrsp hdf hsaved hkept ?_ ?_ ?_
  · show Run x t st.regs.rax.toBitVec.toNat c.st
    rw [hax]; exact hrun
  · exact StOK.put (t := t.noMem) hc hpl hargs hrun hres
  · exact Satisfies.mono (sepConj_mono_right (sepConj_mono_left (fold3 h24 hdd))) hm

open ConLecheX86.F2.Prove.Walk.GoM (rd_two_next acc_two_next rd_tag_back acc_tag_back rd_tag_at acc_tag_at)
open ConLecheX86.F2.Prove.Store (Behind.behind_none Behind.behind_read Behind.behind_hit Behind.behind_miss Behind.max_reg Behind.unit_back Behind.tag_five)

set_option maxHeartbeats 16000000 in
theorem r_appA {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.WnWasCode.code_inst_rev_was_n k) {V : Tables2}
    {dm dd : Nat} (cal : CalleesM V dm)
    (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hpl : IsPlace x.pl) (c : St V) (f' a' : Nat)
    :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.appA c f' a') := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hbx, hax, hcont, hf', ha', hc⟩ := hpre
  obtain ⟨hsa, hva, hwW, hrA, hwN, hwK⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hsi1, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only at hdi32 hdec hsi1 hcut hrsp hsa hva hwN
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
  have hwT : WrOK (s.regs.r14.toBitVec + oWn) (8 * wnWords) := by rw [h14]; exact hwN
  replace hwK : ConLecheX86.Hand.Kept.WkTab.WkAcc s.regs.r14.toBitVec := by rw [h14]; exact hwK
  obtain ⟨Kv, hKv⟩ : ∃ Kv, keyOf x t = Kv := ⟨_, rfl⟩
  obtain ⟨Yv, hYv⟩ : ∃ Yv, slotAddr x t = Yv := ⟨_, rfl⟩
  simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [e24, e16, e8, e0, ← h14, ← h15, hKv, hYv]
  xstep 5
  have hM := Behind.max_reg hax hbx hf32 ha32
  have hkey : s.regs.rbx.toBitVec + s.regs.rax.toBitVec * 1073741824#64 * 4#64 = pack f' a' := ConLecheX86.F2.Prove.Store.AppKey.key_mul hbx hax hf32 ha32
  have hAs : ((s.regs.rax.toBitVec * 1073741824#64) >>> 30).toNat = a' := ConLecheX86.F2.Prove.Store.AppKey.arg_back hax ha32
  generalize BitVec.setWidth 64 (if (BitVec.setWidth 32 s.regs.rax.toBitVec).ult (BitVec.setWidth 32 s.regs.rbx.toBitVec) = true
    then BitVec.setWidth 32 s.regs.rbx.toBitVec else BitVec.setWidth 32 s.regs.rax.toBitVec) = M at hM ⊢
  generalize s.regs.rbx.toBitVec + s.regs.rax.toBitVec * 1073741824#64 * 4#64 = K at hkey ⊢
  generalize s.regs.rax.toBitVec * 1073741824#64 = A0 at hAs ⊢
  have hM3 : (M + 3#64).toNat = max f' a' + 3 := by rw [BitVec.toNat_add, hM]; simp only [BitVec.toNat_ofNat]; lia
  have htopn : c.img.top < 2 ^ 64 := by have h1 := hc.ok.top; have h2 := hc.ok.wf2.top_le; have h3 := hc.ok.wf2.cap_le; lia
  xstep 3
  ·
    have hMt : M + 3#64 = BitVec.ofNat 64 c.img.top := by assumption
    have htop : max f' a' + 3 = c.img.top := by
      have h := congrArg BitVec.toNat hMt
      rwa [hM3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htopn] at h
    rw [hMt]
    try simp only [MkApp.n_mk]
    refine exit_runs (fun m0 hm0 => ?_)
    xgoto hk hm0
    xstep 3
    generalize A0 >>> 30 = A1 at hAs ⊢
    have hA1 : A1.toNat < c.img.us.length := by rw [hAs]; lia
    refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp (ConLecheX86.F2.Prove.Walk.GoM.rd_unit_at (a := s.regs.r15.toBitVec) (C := A1) (by xent) hA1)
      (ConLecheX86.F2.Prove.Walk.GoM.acc_unit_at hB hA1 hws))) WrM.reg32 ?_
    xnorm
    xrun hk
    ·
      xend
      exact go_exh h14 h15 hdf (Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩) (by
        rw [← sepConj_assoc] at hm; exact hm)
    ·
      have hroom : (BitVec.ofNat 64 (c.img.limit - 3)).ult (BitVec.ofNat 64 c.img.top) = false := by assumption
      have htop3 : c.img.top + 3 ≤ c.img.us.length := by
        have hlimw : c.img.limit = c.img.us.length := hc.ok.limit.trans hc.ok.arena.len.symm
        have hl := hc.ok.wf2.top_le
        have hcp := hc.ok.wf2.cap_le
        have h2 := hc.ok.wf2.top_two
        have ht := hc.ok.top
        have hli := hc.ok.limit
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hroom
        lia
      have hTW : WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 c.img.top * 4#64) (4 * (c.img.us.length - c.img.top)) := by
        rw [h15]; exact hsa'.wr.unit (by rw [BitVec.toNat_ofNat]; lia) hc.ok.floor (by lia) hws
      xrun hk
      refine ConLecheX86.F2.Prove.Walk.Wn.wpS_nput (c := c.ws.nst) (i := x.pl) (e := t.regs.rdi.toBitVec.toNat) (d := t.regs.rbp.toBitVec.toNat) (F := ?F) (S := s.regs.r14.toBitVec) rfl hc.memo.1 hpl ?hcx ?hdx hwT hwK ?hF ?_
      case hcx => exact hYv.symm
      case hdx => exact hKv.symm.trans (by rw [hc.memo.2.1])
      case hF => simp only [OldPart]; xent
      xrun hk
      xend
      have htopN : (BitVec.ofNat 64 c.img.top).toNat = c.img.top := by rw [BitVec.toNat_ofNat]; lia
      have hroom' : c.st.top + 3 ≤ c.st.cap := by rw [← hc.ok.top, ← hc.ok.arena.len]; exact htop3
      obtain ⟨st', hmk, hok'⟩ := hc.ok.new_app hf' ha' htop hroom' (MkApp.hdrApp5_ok hc.ok.arena hf' ha') (MkApp.hdrApp5_fvr _ _ _)
      have hgr := Grow2.new c.img f' a' (MkApp.hdrApp5 (c.img.us.getD f' 0) (c.img.us.getD a' 0))
      obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.mp hf'
      obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.mp ha'
      have hspec := mkApp2_spec hc.ok.wf hef hea hmk
      have hc1 := hc.maker hok' (cal.keep.app hmk hc.ok hok' hgr hc.vok) hc.vacc hgr hspec.2.1
      refine put_end (t := t) hpl hargs hdd (by lia) _ (BitVec.setWidth 32 (BitVec.ofNat 64 c.img.top))
        (by rw [BitVec.toNat_setWidth, htopN, hc.ok.top]; exact Nat.mod_eq_of_lt (by rw [← hc.ok.top]; lia))
        (by show s.regs.rsp.toBitVec + 32#64 = _; rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf ⟨rfl, hbp, h12, h13, h14, h15⟩
        (Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩)
        (by show (BitVec.ofNat 64 c.img.top).toNat = _
            rw [htopN, hc.ok.top]) (hcont _ _ hmk) hc1 ?_
      rw [hkey, pack_loU, pack_hiU hf32, hbx, hAs, htopN, MkApp.hdr3_fold, ofNat_add_ofNat,
        ← e0, ← e16, ← e8, ← e24, h14, h15, ← hKv, ← hYv] at hm
      simp only [cellsAt, OldPart, newImg2, HotImg.n, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
      simp only [markLaw_st]
      simp only [St.put, MemN.put]
      xsep hm
  · have hne : max f' a' + 3 ≠ c.img.top := by
      intro h
      have h0 : (M + 3#64 == BitVec.ofNat 64 c.img.top) = false := by assumption
      have h1 : M + 3#64 = BitVec.ofNat 64 c.img.top := BitVec.eq_of_toNat_eq (by
        rw [hM3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htopn, h])
      rw [h1] at h0; simp at h0
    have hrdb := Behind.behind_read hc.ok hf' ha' hne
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
      xrun hk stops ["inst_rev_was_n__nbehk", "inst_rev_was_n__nbeho"]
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
        xrun hk stops ["inst_rev_was_n__nbehk"]
        ·
          have hr6 : (1#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (c.img.us.getD (max f' a') 0#32)) - 6#32) = true := by assumption
          rw [MkApp.tag_range6] at hr6
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hr6
          xcut (.appT c f' a')
          · exact ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hkey, Behind.behind_miss hc.ok hf' ha' (fun h => by
              have h7 : 5 ≤ (c.img.us.getD (max f' a') 0#32).toNat % 256 ∧ (c.img.us.getD (max f' a') 0#32).toNat % 256 ≤ 7 := h.1
              lia), hcont, hf', ha', hc⟩
          · rw [← e0, ← e16, ← e8, ← e24, h14, h15, ← hKv, ← hYv] at hm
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
            · rw [← e0, ← e16, ← e8, ← e24, h14, h15, ← hKv, ← hYv] at hm
              simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
              xsep hm
          ·
            have hr5 : BitVec.setWidth 8 (c.img.us.getD (BitVec.toNat (M + 3#64)) 0#32) = 5#8 := by assumption
            rw [hM3] at hr5
            have hmk := Behind.behind_hit hc.ok hf' ha' hne htag (Behind.tag_five.mp hr5) h1 h2
            refine ConLecheX86.F2.Prove.Walk.Wn.wpS_nput (c := c.ws.nst) (i := x.pl) (e := t.regs.rdi.toBitVec.toNat) (d := t.regs.rbp.toBitVec.toNat) (F := ?F) (S := s.regs.r14.toBitVec) rfl hc.memo.1 hpl ?hcx ?hdx hwT hwK ?hF ?_
            case hcx => exact hYv.symm
            case hdx => exact hKv.symm.trans (by rw [hc.memo.2.1])
            case hF => simp only [OldPart]; xent
            xrun hk
            xend
            refine put_end (t := t) hpl hargs hdd (by lia) c (BitVec.setWidth 32 (M + 3#64))
              (by rw [BitVec.toNat_setWidth, hM3]; exact Nat.mod_eq_of_lt (by lia))
              (by show s.regs.rsp.toBitVec + 32#64 = _; rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf ⟨rfl, hbp, h12, h13, h14, h15⟩
              (Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩)
              (by show (M + 3#64).toNat = _; exact hM3) (hcont _ _ hmk) hc ?_
            rw [← e0, ← e16, ← e8, ← e24, h14, h15, ← hKv, ← hYv] at hm
            simp only [cellsAt, OldPart, put_wn (t := t) hc, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
            simp only [markLaw_st]
            simp only [St.put, MemN.put]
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
          · rw [← e0, ← e16, ← e8, ← e24, h14, h15, ← hKv, ← hYv] at hm
            simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
            xsep hm
        ·
          have hr5 : BitVec.setWidth 8 (c.img.us.getD (BitVec.toNat (M + 3#64)) 0#32) = 5#8 := by assumption
          rw [hM3] at hr5
          have hmk := Behind.behind_hit hc.ok hf' ha' hne htag (Behind.tag_five.mp hr5) h1 h2
          refine ConLecheX86.F2.Prove.Walk.Wn.wpS_nput (c := c.ws.nst) (i := x.pl) (e := t.regs.rdi.toBitVec.toNat) (d := t.regs.rbp.toBitVec.toNat) (F := ?F) (S := s.regs.r14.toBitVec) rfl hc.memo.1 hpl ?hcx ?hdx hwT hwK ?hF ?_
          case hcx => exact hYv.symm
          case hdx => exact hKv.symm.trans (by rw [hc.memo.2.1])
          case hF => simp only [OldPart]; xent
          xrun hk
          xend
          refine put_end (t := t) hpl hargs hdd (by lia) c (BitVec.setWidth 32 (M + 3#64))
            (by rw [BitVec.toNat_setWidth, hM3]; exact Nat.mod_eq_of_lt (by lia))
            (by show s.regs.rsp.toBitVec + 32#64 = _; rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf ⟨rfl, hbp, h12, h13, h14, h15⟩
            (Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩)
            (by show (M + 3#64).toNat = _; exact hM3) (hcont _ _ hmk) hc ?_
          rw [← e0, ← e16, ← e8, ← e24, h14, h15, ← hKv, ← hYv] at hm
          simp only [cellsAt, OldPart, put_wn (t := t) hc, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
          simp only [markLaw_st]
          simp only [St.put, MemN.put]
          xsep hm
    ·
      have hz : (u64At c.img.us (BitVec.toNat (M + 3#64) + 1) == K) = false := by assumption
      have hna := app_notApp hkey hf32 hz
      xrun hk
      xcut (.appT c f' a')
      · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hkey, Behind.behind_miss hc.ok hf' ha' (fun h => hna ?_),
          hcont, hf', ha', hc⟩
        rw [hM3]; exact h.2.2
      · rw [← e0, ← e16, ← e8, ← e24, h14, h15, ← hKv, ← hYv] at hm
        simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
        xsep hm

end ConLecheX86.F2.Prove.Walk.GoN.Was
