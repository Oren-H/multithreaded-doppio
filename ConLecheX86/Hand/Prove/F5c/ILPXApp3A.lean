import ConLecheX86.Hand.Prove.F5c.ILPXApp3
import ConLecheX86.F2.Prove.Store.WordRd

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2 cacheWords2)
open ConLecheX86.Prove.F5c (LPLists ULoc WalkCells StackCells StackFit LvOK u32Of)
open ConLecheX86.Prove.F5c.ILPGo (Frame7 bufAt IsBin any_frame any_absorb stackCells_split)

namespace ConLecheX86.Hand.Prove.F5c.ILPX.App3

open ConLecheX86.Hand.Lx
open ConLecheX86.F2.Prove.F5c ConLecheX86.Hand.Prove.F5c.ILPX ILPX.App
open ConLecheX86.Hand.Prove.F5c.ILPX.Put2
open ConLecheX86.Hand.Prove.F5c.ILPX.Out (lxTCells_eq lpMem_eq ofNat_hOf)
open ConLecheX86.F2.Prove.F5c.ILPTop (setW64 rdNameU rdTagU)
open ConLecheX86.Prove.F5c.ILPGo.Const (wpS_rd_intro drop_of ofNat_toNat_of_lt)
open ConLecheX86.F2.Prove.Store.WordRd (rd_u32_0 rd_u64 rd_u8back acc_unitR acc_unitR0)
open ConLecheX86.F2.Prove.Store.FixRun (acc_unit0 rd_tagU wpS_rdU)

variable [XHost]

open ConLecheX86.Hand.Prove.F5c.ILPXCode2 in
theorem nnew_at {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k) :
    XInfixAt d5 (k + c0.length + c1.length + c2.length + c2b.length + c3.length + c4.length + c5.length + c6.length + c7.length + c8.length +
      c8b.length + c9.length + c10.length + c11.length + c12.length + a0.length + b0.length + b4.length + b5.length + d0.length + d1.length +
      d2.length + d3.length + d4.length) := by
  have h := X86WP.infix_append_right (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left
    (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left
    (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left
    (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left
    (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (show XInfixAt (c0
    ++ c1 ++ c2 ++ c2b ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c8b ++ c9 ++ c10 ++ c11 ++ c12 ++ a0 ++ b0 ++ b4 ++ b5 ++ d0 ++ d1 ++ d2 ++ d3 ++ d4 ++
    d5 ++ b1 ++ b2 ++ b6 ++ b7 ++ e0 ++ e1 ++ e2 ++ e3 ++ b10 ++ e4 ++ e5 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++
    b21 ++ b22 ++ b23) k from hk)))))))))))))))))))))))))
  simpa only [List.length_append, Nat.add_assoc] using h

set_option maxHeartbeats 16000000 in
/-- **`app_a`**: the key in `r9`, the younger child in `rcx`, and the place right behind it: the arena's top: the node is new and made there in place; the node that stands
there; or none: the table (`appT`). -/
theorem r_appA {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k) (H : Hyps V dm N)
    (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (f a f' : Nat) (s1 : ILPX) (ls : LS V) :
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.appA f a f' s1 ls) := by
  xenter hk
  obtain ⟨hF, hmiss, hv, hfh, hah, hbx, h1, hf'32, hg1, ⟨h2, ha'32, hls, hda'⟩, hext⟩ := hpre
  have hF0 := hF
  obtain ⟨hsp, hrbx, hrbp, h12, h14, h15, hdf, hkept, hfa, hlim⟩ := hF
  obtain ⟨-, ⟨⟨hpx, -, -, -, -, -, -, -, -, -, -, hfit⟩, -⟩, ⟨⟨hsacc, -, -, -, harea⟩, -⟩, -⟩ := id hfa
  obtain ⟨a', hax⟩ : ∃ a', s.regs.rax.toBitVec.toNat = a' := ⟨_, rfl⟩
  rw [hax] at h2 ha'32 hda'
  have hf' : (ls.st.decodeE f').isSome := isSome_ext hext hg1.2.2
  have hcont : ∀ r st', ls.st.mkApp2 f' a' = some (r, st') → goM x (hOf t) (LS.msX x (LS.ofArgs x)) = some (r, putX x { LS.msX x ls with st := st' } (hOf t) r) :=
    fun r st' hmk => gx_app_run hmiss hv hfh hah h1 h2 (internX_of (s := LS.msX x ls) hmk)
  have hcs : cStackSlack = 331776 := rfl
  have htl := t.regs.rsp.toBitVec.isLt
  have hfit1 := hfit.1
  have h24 : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hrs, -⟩ := StackArea.guard harea (slack := 24) h24
  rw [← hsp] at hrs
  have et := (fr3 hsp).1
  have hs24 : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by rw [hsp, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  obtain ⟨hf2, hfw, hf32⟩ := ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hls.img hf'
  obtain ⟨ha2, haw, ha32⟩ := ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hls.img hda'
  have hsa' := hsacc.of_grow hls.step.1
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa'.state
  have hB : RdOK s.regs.r15.toBitVec (4 * ls.img.us.length) := by rw [h15]; exact hsa'.arena
  have hws : ls.img.us.length ≤ 2 ^ 32 := hls.img.arena.len ▸ hls.img.wf2.cap_le
  have hstk : ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ keyOf t) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ lxOff x (keyOf t)) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r13.toBitVec) ∗
      StackCells x.lo s.regs.rsp.toBitVec ⊢ StackCells x.lo (s.regs.rsp.toBitVec + 24#64) := stack3 (by rw [← et]; exact h24) (by omega)
  obtain ⟨Kv, hKv⟩ : ∃ Kv, keyOf t = Kv := ⟨_, rfl⟩
  obtain ⟨Yv, hYv⟩ : ∃ Yv, lxOff x (keyOf t) = Yv := ⟨_, rfl⟩
  rw [mem3_fr hsp, ← h15, ← h14]
  rw [hYv, hKv] at hstk ⊢
  simp only [StoreCells2, HotCellsApp2, HotCells]
  xstep 6
  have hM := ConLecheX86.F2.Prove.Store.Behind.max_reg hax hbx hf32 ha32
  have hkey : s.regs.rax.toBitVec <<< 32 + s.regs.r13.toBitVec = pack f' a' := ConLecheX86.F2.Prove.Walk.GoM.key_lea hbx hax hf32 ha32
  have hAs : (s.regs.rax.toBitVec <<< 32 >>> 32).toNat = a' := by
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, hax, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  generalize BitVec.setWidth 64 (if (BitVec.setWidth 32 s.regs.rax.toBitVec).ult (BitVec.setWidth 32 s.regs.r13.toBitVec) = true
    then BitVec.setWidth 32 s.regs.r13.toBitVec else BitVec.setWidth 32 s.regs.rax.toBitVec) = M at hM ⊢
  generalize s.regs.rax.toBitVec <<< 32 + s.regs.r13.toBitVec = K at hkey ⊢
  generalize s.regs.rax.toBitVec <<< 32 = A0 at hAs ⊢
  have hM3 : (M + 3#64).toNat = max f' a' + 3 := by rw [BitVec.toNat_add, hM]; simp only [BitVec.toNat_ofNat]; omega
  have htopn : ls.img.top < 2 ^ 64 := by have h1 := hls.img.top; have h2 := hls.img.wf2.top_le; have h3 := hls.img.wf2.cap_le; omega
  xstep 3
  ·
    have hMt : M + 3#64 = BitVec.ofNat 64 ls.img.top := by assumption
    have htop : max f' a' + 3 = ls.img.top := by
      have h := congrArg BitVec.toNat hMt
      rwa [hM3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htopn] at h
    rw [hMt]
    try simp only [ConLecheX86.F2.Prove.Store.MkApp.n_mk]
    have hf1 : s.regs.r13.toBitVec.toNat < ls.img.us.length := by omega
    have ha1 : (A0 >>> 32).toNat < ls.img.us.length := by rw [hAs]; omega
    refine X86WP.Loop.exit_goto_at (nnew_at hk) (X86WP.Loop.label_head (nnew_at hk) rfl) rfl ?_
    refine wpS_rdU (rd_u32_0 (a := s.regs.r15.toBitVec) (idx := s.regs.r13.toBitVec) (us := ls.img.us) (by xent) hf1) fun hRf => ?_
    refine wpS_rdU (rd_u32_0 (a := s.regs.r15.toBitVec) (idx := A0 >>> 32) (us := ls.img.us) (by xent) ha1) fun hRa => ?_
    have hAf : RdOK (s.regs.r15.toBitVec + s.regs.r13.toBitVec * 4#64) 4 := acc_unitR0 hB (by omega)
    have hAa : RdOK (s.regs.r15.toBitVec + A0 >>> 32 * 4#64) 4 := acc_unitR0 hB (by omega)
    xstep 19
    all_goals clear hRf hRa hAf hAa
    ·
      xend
      exact go_exh GiveUp.exhausted h14 h15 hdf hkept (drop_of (by xent) hm)
    ·
      have hroom : (BitVec.ofNat 64 (ls.img.limit - 3)).ult (BitVec.ofNat 64 ls.img.top) = false := by assumption
      have htop3 : ls.img.top + 3 ≤ ls.img.us.length := by
        have hlimw : ls.img.limit = ls.img.us.length := hls.img.limit.trans hls.img.arena.len.symm
        have hl := hls.img.wf2.top_le
        have hcp := hls.img.wf2.cap_le
        have h2 := hls.img.wf2.top_two
        have ht := hls.img.top
        have hli := hls.img.limit
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hroom
        omega
      have hTW : WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 ls.img.top * 4#64) (4 * (ls.img.us.length - ls.img.top)) := by
        rw [h15]; exact hsa'.wr.unit (by rw [BitVec.toNat_ofNat]; omega) hls.img.floor (by omega) hws
      xstep 7
      subst hv
      xnorm
      have htopN : (BitVec.ofNat 64 ls.img.top).toNat = ls.img.top := by rw [BitVec.toNat_ofNat]; omega
      have hroom' : ls.st.top + 3 ≤ ls.st.cap := by rw [← hls.img.top, ← hls.img.arena.len]; exact htop3
      obtain ⟨st', hmk, hok'⟩ := hls.img.new_app hf' hda' htop hroom' (ConLecheX86.F2.Prove.Store.MkApp.hdrApp5_ok hls.img.arena hf' hda') (ConLecheX86.F2.Prove.Store.MkApp.hdrApp5_fvr _ _ _)
      have hgr := Grow2.new ls.img f' a' (ConLecheX86.F2.Prove.Store.MkApp.hdrApp5 (ls.img.us.getD f' 0) (ls.img.us.getD a' 0))
      have hls2 := LS.OK.ofMk (v := .app f' a') hls ⟨hf', hda'⟩ hmk hok' (H.callees.keep.app hmk hls.img hok' hgr hls.vok) hls.vacc hgr (fun w hw => absurd hw (List.not_mem_nil))
      refine put_tail hk (ls := ⟨st', newImg2 ls.img f' a' (ConLecheX86.F2.Prove.Store.MkApp.hdrApp5 (ls.img.us.getD f' 0) (ls.img.us.getD a' 0)), ls.vi, ls.lxws⟩) (r := ls.st.top)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hfa ?_ ?_ (hcont _ _ hmk) ?_ (by rw [← hls.img.top]; omega) hls2 ?_
      · exact et.symm
      · exact hrbx
      · exact hrbp
      · exact h12
      · rfl
      · exact h14
      · exact h15
      · exact hdf
      · exact hKv.symm
      · exact hYv.symm
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 ls.img.top))).toNat = _
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, htopN, hls.img.top, Nat.mod_eq_of_lt (by rw [← hls.img.top]; omega : ls.st.top < 2 ^ 32)]
        exact Nat.mod_eq_of_lt (by rw [← hls.img.top]; omega)
      · rw [et]
        refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_left hstk))
        rw [hkey, pack_loU, pack_hiU hf32, hbx, hAs, htopN, ConLecheX86.F2.Prove.Store.MkApp.hdr3_fold, ofNat_add_ofNat, ← h14, ← h15]
        simp only [newImg2, HotImg.n, StoreCells2, HotCellsApp2]
        xent
  · have hne : max f' a' + 3 ≠ ls.img.top := by
      intro h
      have h0 : (M + 3#64 == BitVec.ofNat 64 ls.img.top) = false := by assumption
      have h1 : M + 3#64 = BitVec.ofNat 64 ls.img.top := BitVec.eq_of_toNat_eq (by
        rw [hM3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htopn, h])
      rw [h1] at h0; simp at h0
    have hrdb := ConLecheX86.F2.Prove.Store.Behind.behind_read hls.img hf' hda' hne
    have hb64 : (M + 3#64).toNat + 1 + 1 < ls.img.us.length := by rw [hM3]; omega
    have hb0 : (M + 3#64).toNat < ls.img.us.length := by omega
    have hMl : M.toNat < ls.img.us.length := by rw [hM]; omega
    refine wpS_rdU (rd_u64 (a := s.regs.r15.toBitVec) (idx := M + 3#64) (us := ls.img.us) (c := 4) (by xent) rfl rfl hb64)
      fun hRk => ?_
    have hAk : RdOK (s.regs.r15.toBitVec + (M + 3#64) * 4#64 + 4#64) 8 := acc_unitR (c := 4) hB (by omega) (by decide)
    xstep 2
    all_goals clear hRk hAk
    ·
      have hz : u64At ls.img.us (BitVec.toNat (M + 3#64) + 1) = K := by assumption
      obtain ⟨h1, h2⟩ := ConLecheX86.F2.Prove.Walk.GoM.app_hit_units hkey hf32 ha32 hz
      have hiM := ConLecheX86.F2.Prove.Store.Behind.unit_back hM (by omega : max f' a' < 2 ^ 32)
      rw [hM3] at h1 h2
      have hmem2 : ∀ m : DataMem, SepProp.Satisfies (((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ Kv) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ Yv) ∗
          (s.regs.rsp.toBitVec ↦₆₄ t.regs.r13.toBitVec) ∗ StackCells x.lo s.regs.rsp.toBitVec ∗
          ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img ∗ V.cells s.regs.r14.toBitVec ls.vi ∗ x.L.cells ∗
            LimitCell s.regs.r14.toBitVec x.lim ∗ WalkCells s.regs.r14.toBitVec x.gen x.wbase x.ws ∗ LxTCells s.regs.r14.toBitVec x.lxb ls.lxws) ∗ R)) m →
          SepProp.Satisfies (Mem3 x R ra t ls) m := fun m hm => by rw [mem3_fr hsp, ← h15, ← h14, hYv, hKv]; exact hm
      have hR8 := fun (P F : SepProp) (h : P ⊢ X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec ls.img.us ∗ F) =>
        rd_u8back (idx := M + 3#64) (j := max f' a') h hM3 (by rw [hM] at hMl; exact hMl) (by omega)
      rw [← hiM] at hR8
      refine ConLecheX86.F2.Prove.Store.WordRd.exS_rd (hR8 _ _ (by xent)) fun hRb => ?_
      xrun hk
      ·
        have hy5 : BitVec.setWidth 8 (ls.img.us.getD (BitVec.toNat ((M + 3#64) * 4#64 - 12#64) / 4) 0#32) = 5#8 := by assumption
        rw [hiM] at hy5
        have hy5' := ConLecheX86.F2.Prove.Store.Behind.tag_five.mp hy5
        refine X86WP.Loop.exit_cut (C := cuts V N x R ra t) (.behk f' a' ls) rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
        case pre => exact ⟨frame_mv hF0 rfl rfl rfl rfl rfl rfl hdf rfl rfl rfl rfl, hkey, hM3, hne, ⟨by omega, by omega⟩, h1, h2, hcont, hf', hda', hls⟩
        case mem => refine hmem2 m ?_; simp only [StoreCells2, HotCellsApp2]; xsep hm
        case meas => show 23 < 24; decide
      ·
        have hn5 : (BitVec.setWidth 8 (ls.img.us.getD (BitVec.toNat ((M + 3#64) * 4#64 - 12#64) / 4) 0#32) == 5#8) = false := by assumption
        rw [hiM] at hn5
        simp only [beq_eq_false_iff_ne, ne_eq] at hn5
        have hn5' : ¬ (ls.img.us.getD (max f' a') 0#32).toNat % 256 = 5 := fun h => hn5 (ConLecheX86.F2.Prove.Store.Behind.tag_five.mpr h)
        have hr6 : (1#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (ls.img.us.getD (BitVec.toNat ((M + 3#64) * 4#64 - 12#64) / 4) 0#32)) - 6#32) = true := by assumption
        rw [ConLecheX86.F2.Prove.Store.MkApp.tag_range6, hiM] at hr6
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hr6
        refine X86WP.Loop.exit_cut (C := cuts V N x R ra t) (.appT f' a' ls) rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
        case pre => exact ⟨frame_mv hF0 rfl rfl rfl rfl rfl rfl hdf rfl rfl rfl rfl, hkey, ConLecheX86.F2.Prove.Store.Behind.behind_miss hls.img hf' hda' (fun h => by
            have h7 : 5 ≤ (ls.img.us.getD (max f' a') 0#32).toNat % 256 ∧ (ls.img.us.getD (max f' a') 0#32).toNat % 256 ≤ 7 := h.1
            omega), hcont, hf', hda', hls⟩
        case mem => refine hmem2 m ?_; simp only [StoreCells2, HotCellsApp2]; xsep hm
        case meas => show 22 < 24; decide
      ·
        have hr6 : (1#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (ls.img.us.getD (BitVec.toNat ((M + 3#64) * 4#64 - 12#64) / 4) 0#32)) - 6#32) = false := by assumption
        rw [ConLecheX86.F2.Prove.Store.MkApp.tag_range6, hiM] at hr6
        simp only [Bool.not_eq_false', decide_eq_true_eq] at hr6
        refine X86WP.Loop.exit_cut (C := cuts V N x R ra t) (.behk f' a' ls) rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
        case pre => exact ⟨frame_mv hF0 rfl rfl rfl rfl rfl rfl hdf rfl rfl rfl rfl, hkey, hM3, hne, ⟨by omega, by omega⟩, h1, h2, hcont, hf', hda', hls⟩
        case mem => refine hmem2 m ?_; simp only [StoreCells2, HotCellsApp2]; xsep hm
        case meas => show 23 < 24; decide
    ·
      have hz : (u64At ls.img.us (BitVec.toNat (M + 3#64) + 1) == K) = false := by assumption
      have hna := ConLecheX86.F2.Prove.Walk.GoM.app_notApp hkey hf32 hz
      xrun hk
      refine X86WP.Loop.exit_cut (C := cuts V N x R ra t) (.appT f' a' ls) rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
      case pre =>
        refine ⟨frame_mv hF0 rfl rfl rfl rfl rfl rfl hdf rfl rfl rfl rfl, hkey, ConLecheX86.F2.Prove.Store.Behind.behind_miss hls.img hf' hda' (fun h => hna ?_), hcont, hf', hda', hls⟩
        rw [hM3]; exact h.2.2
      case mem => show SepProp.Satisfies (Mem3 x R ra t ls) m; rw [mem3_fr hsp, ← h15, ← h14, hYv, hKv]; simp only [StoreCells2, HotCellsApp2]; xsep hm
      case meas => show 22 < 24; decide

set_option maxHeartbeats 8000000 in
theorem r_behk {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k) (_H : Hyps V dm N)
    (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (f' a' : Nat) (ls : LS V) :
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.behk f' a' ls) := by
  xenter hk
  obtain ⟨hF, hkey, hcx, hne, hy, h1, h2, hcont, hf', hda', hls⟩ := hpre
  have hF0 := hF
  obtain ⟨hsp, hrbx, hrbp, h12, h14, h15, hdf, hkept, hfa, hlim⟩ := hF
  obtain ⟨-, ⟨⟨-, -, -, -, -, -, -, -, -, -, -, hfit⟩, -⟩, ⟨⟨hsacc, -, -, -, harea⟩, -⟩, -⟩ := id hfa
  have hcs : cStackSlack = 331776 := rfl
  have htl := t.regs.rsp.toBitVec.isLt
  have hfit1 := hfit.1
  have h24 : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hrs, -⟩ := StackArea.guard harea (slack := 24) h24
  rw [← hsp] at hrs
  have et := (fr3 hsp).1
  have hs24 : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by rw [hsp, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hB : RdOK s.regs.r15.toBitVec (4 * ls.img.us.length) := by rw [h15]; exact (hsacc.of_grow hls.step.1).arena
  have hws : ls.img.us.length ≤ 2 ^ 32 := hls.img.arena.len ▸ hls.img.wf2.cap_le
  have hrdb := ConLecheX86.F2.Prove.Store.Behind.behind_read hls.img hf' hda' hne
  have hstk : ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ keyOf t) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ lxOff x (keyOf t)) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r13.toBitVec) ∗
      StackCells x.lo s.regs.rsp.toBitVec ⊢ StackCells x.lo (s.regs.rsp.toBitVec + 24#64) := stack3 (by rw [← et]; exact h24) (by omega)
  have hBl := s.regs.r15.toBitVec.isLt
  rw [mem3_fr hsp, storeCells_eq, ← h15, ← h14]
  have hea : (s.regs.r15.toBitVec + s.regs.rcx.toBitVec * 4#64 - s.regs.r15.toBitVec).toNat = 4 * (max f' a' + 3) := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hcx]; omega
  have hokT : RdOK (s.regs.r15.toBitVec + s.regs.rcx.toBitVec * 4#64) 1 := hB.within (by rw [hea]; omega)
  refine wpS_rd_intro (a := s.regs.r15.toBitVec + s.regs.rcx.toBitVec * 4#64) (w := .W8) (v := BitVec.setWidth 8 (ls.img.us.getD s.regs.rcx.toBitVec.toNat 0#32))
    (rdTagU (F := ?_) (by xent) hcx (by omega) (by omega)) (fun hrdT => ?_)
  rw [hcx] at hrdT
  xstep 3
  all_goals clear hrdT hokT hea
  ·
    rename_i hb
    simp only [beq_eq_false_iff_ne, ne_eq] at hb
    refine X86WP.Loop.exit_cut (C := cuts V N x R ra t) (.appT f' a' ls) rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
    case pre => exact ⟨frame_mv hF0 rfl rfl rfl rfl rfl rfl hdf rfl rfl rfl rfl, hkey,
      ConLecheX86.F2.Prove.Store.Behind.behind_miss hls.img hf' hda' (fun h => hb (ConLecheX86.F2.Prove.Store.Behind.tag_five.mpr h.2.1)), hcont, hf', hda', hls⟩
    case mem => show SepProp.Satisfies (Mem3 x R ra t ls) m; rw [mem3_fr hsp, storeCells_eq, ← h15, ← h14]; exact hm
    case meas => show 22 < 23; decide
  ·
    rename_i hb
    have hmk := ConLecheX86.F2.Prove.Store.Behind.behind_hit hls.img hf' hda' hne hy (ConLecheX86.F2.Prove.Store.Behind.tag_five.mp hb) h1 h2
    xstep 4
    refine put_tail hk (ls := ls) (r := max f' a' + 3) et.symm hrbx hrbp h12 rfl h14 h15 hdf hfa rfl rfl (hcont _ _ hmk) ?_ (by omega) hls ?_
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat = _
      simp only [BitVec.toNat_setWidth, hcx]; omega
    · rw [et]
      refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_left hstk))
      rw [storeCells_eq, ← h14, ← h15]
      xent

set_option maxHeartbeats 8000000 in
/-- **`ntab`**: the first place of the key's path in T_APP; the node, or `st_mk_app_swk` from there. -/
theorem r_appT {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k) (H : Hyps V dm N)
    (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (f' a' : Nat) (ls : LS V) :
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.appT f' a' ls) := by
  xenter hk
  obtain ⟨hF, hkey, hnb, hcont, hf', ha', hls⟩ := hpre
  have hF0 := hF
  obtain ⟨hsp, hrbx, hrbp, h12, h14, h15, hdf, hkept, hfa, hlim⟩ := hF
  obtain ⟨-, ⟨⟨-, -, -, -, -, -, -, -, -, -, -, hfit⟩, -⟩, ⟨⟨hsacc, -, -, -, harea⟩, -⟩, hal⟩ := id hfa
  have hcs : cStackSlack = 331776 := rfl
  have htl := t.regs.rsp.toBitVec.isLt
  have hfit1 := hfit.1
  have hs24 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by rw [hsp, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.mp hf'
  obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.mp ha'
  obtain ⟨hf2, hfw, hf32⟩ := ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hls.img hf'
  obtain ⟨ha2, haw, ha32⟩ := ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hls.img ha'
  have hsa' := hsacc.of_grow hls.step.1
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa'.state
  have hB : RdOK s.regs.r15.toBitVec (4 * ls.img.us.length) := by rw [h15]; exact hsa'.arena
  have hT := hsa'.tapp
  have hsa2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img := by rw [h14, h15]; exact hsa'
  have hsl3 := ConLecheX86.F2.Prove.Store.MkApp.slot_facts2 hls.img (by omega)
  have hws : ls.img.us.length ≤ 2 ^ 32 := hls.img.arena.len ▸ hls.img.wf2.cap_le
  have hlen : ls.img.tapp.slots.length = ls.img.tapp.n := hls.img.tapp.len
  have hpow : ls.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hls.img.tapp.lg_le
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 32) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at this
  have hsplit : StackCells x.lo s.regs.rsp.toBitVec = memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ StackCells x.lo (s.regs.rsp.toBitVec - 8#64) := stackCells_split (by omega)
  obtain ⟨Kv, hKv⟩ : ∃ Kv, keyOf t = Kv := ⟨_, rfl⟩
  obtain ⟨Yv, hYv⟩ : ∃ Yv, lxOff x (keyOf t) = Yv := ⟨_, rfl⟩
  rw [mem3_fr hsp, ← h15, ← h14, hYv, hKv, hsplit]
  simp only [StoreCells2, HotCellsApp2]
  xstep 4
  have hhome : ConLecheX86.Hand.Prove.Store.HotSeq.slotSeq ls.img.tapp (pack f' a') 0 < ls.img.tapp.n :=
    ConLecheX86.Hand.Prove.Store.HotSeq.slotSeq_lt _ _ _
  have hdx : (BitVec.ofInt 64 ((BitVec.unsigned (21474836484#64 * s.regs.r9.toBitVec) *
      (BitVec.ofNat 64 ls.img.tapp.limit).unsigned) >>> 64)).toNat = ConLecheX86.Hand.Prove.Store.HotSeq.slotSeq ls.img.tapp (pack f' a') 0 := by
    rw [hkey]; exact hls.img.tapp.first_step _
  generalize BitVec.ofInt 64 ((BitVec.unsigned (21474836484#64 * s.regs.r9.toBitVec) *
      (BitVec.ofNat 64 ls.img.tapp.limit).unsigned) >>> 64) = D at hdx ⊢
  have hidx : (D * 4#64).toNat / 4 = ConLecheX86.Hand.Prove.Store.HotSeq.slotSeq ls.img.tapp (pack f' a') 0 := by
    rw [BitVec.toNat_mul, hdx]; simp only [BitVec.toNat_ofNat]
    omega
  have hv3 : (ls.img.tapp.slots.getD ((D * 4#64).toNat / 4) 0#32).toNat + 3 ≤ ls.img.us.length := by
    rw [hidx]; exact hsl3 _ hhome
  have hb4 : (D * 4#64).toNat / 4 < ls.img.tapp.slots.length := by rw [hidx, hlen]; exact hhome
  have hslot : ls.img.tapp.slot (ConLecheX86.Hand.Prove.Store.HotSeq.slotSeq ls.img.tapp (pack f' a') 0) =
      (BitVec.setWidth 64 (ls.img.tapp.slots.getD ((D * 4#64).toNat / 4) 0#32)).toNat := by
    rw [ConLecheX86.F2.Prove.Store.MkApp.zext_toNat, hidx]; rfl
  generalize hv : ls.img.tapp.slots.getD ((D * 4#64).toNat / 4) 0#32 = v at hv3 hslot
  have hDs : D.toNat < ls.img.tapp.slots.length := by rw [hdx, hlen]; exact hhome
  have hDe : D.toNat = (D * 4#64).toNat / 4 := by rw [hidx, hdx]
  have hRs := fun (P F : SepProp) (h : P ⊢ ConLecheX86.Prove.Store.pointsToWords32 ls.img.tapp.base ls.img.tapp.slots ∗ F) =>
    rd_u32_0 (idx := D) (by rw [ConLecheX86.F2.Prove.Store.HotRun.slots_eq] at h; exact h) hDs
  rw [hDe, hv] at hRs
  have hAs : WrOK (ls.img.tapp.base + D * 4#64) 4 := acc_unit0 hT (by omega)
  refine wpS_rdU (hRs _ _ (by xent)) fun hRd => ?_
  xstep 2
  clear hRd hAs hRs
  have hb64 : (BitVec.setWidth 64 v).toNat + 1 + 1 < ls.img.us.length := by rw [ConLecheX86.F2.Prove.Store.MkApp.zext_toNat]; omega
  have hb64' : (BitVec.setWidth 64 v).toNat + 2 < ls.img.us.length := by rw [ConLecheX86.F2.Prove.Store.MkApp.zext_toNat]; omega
  have hv32 : (BitVec.setWidth 64 v).toNat < 2 ^ 32 := by rw [ConLecheX86.F2.Prove.Store.MkApp.zext_toNat]; exact v.isLt
  refine wpS_rdU (rd_u64 (a := s.regs.r15.toBitVec) (idx := BitVec.setWidth 64 v) (us := ls.img.us) (c := 4) (by xent) rfl rfl hb64)
    fun hRk => ?_
  have hAk : RdOK (s.regs.r15.toBitVec + BitVec.setWidth 64 v * 4#64 + 4#64) 8 := acc_unitR (c := 4) hB (by omega) (by decide)
  xstep 2
  all_goals clear hRk hAk
  ·
    rename_i hz
    obtain ⟨h1, h2⟩ := ConLecheX86.F2.Prove.Walk.GoM.app_hit_units hkey hf32 ha32 hz
    clear hz
    rw [← hslot] at h1 h2
    have hmk := ConLecheX86.F2.Prove.Walk.GoP.home_hit hls.img hhome hf32 ha32 hf2 h1 h2
    rw [hslot] at hmk
    refine X86WP.Loop.exit_cut (C := cuts V N x R ra t) (.aout (BitVec.setWidth 64 v).toNat ls) rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
    case pre => exact ⟨frame_mv hF0 rfl rfl rfl rfl rfl rfl hdf rfl rfl rfl rfl, hcont _ _ hmk, rfl, hv32, hls⟩
    case mem => show SepProp.Satisfies (Mem3 x R ra t ls) m; rw [mem3_fr hsp, ← h15, ← h14, hYv, hKv, hsplit]; simp only [StoreCells2, HotCellsApp2]; xsep hm
    case meas => show 1 < 22; decide
  ·
    rename_i hne
    have hna : ConLecheX86.F2.Prove.Store.MkApp.NotApp ls.img.us (ls.img.tapp.slot (ConLecheX86.Hand.Prove.Store.HotSeq.slotSeq ls.img.tapp (pack f' a') 0)) f' a' := by
      rw [hslot]; exact ConLecheX86.F2.Prove.Walk.GoM.app_notApp hkey hf32 hne
    clear hne
    refine ConLecheX86.F2.Prove.Walk.GoM.swk_call3 (dd := 32) (st := ls.st) (img := ls.img) (f := f') (a := a') (d := 0)
      (F := (s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec ∗ (s.regs.rsp.toBitVec + 16#64) ↦₆₄ Kv ∗
        (s.regs.rsp.toBitVec + 8#64) ↦₆₄ Yv ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.r13.toBitVec ∗ StackCells x.lo (s.regs.rsp.toBitVec - 8#64) ∗
        ((V.cells s.regs.r14.toBitVec ls.vi ∗ x.L.cells ∗ LimitCell s.regs.r14.toBitVec x.lim ∗ WalkCells s.regs.r14.toBitVec x.gen x.wbase x.ws ∗
          LxTCells s.regs.r14.toBitVec x.lxb ls.lxws) ∗ R))
      H.callees.swk (by xtgt) (by omega) (by decide) ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [StoreCells2, HotCellsApp2]
      xent
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      omega
    · refine ⟨hls.img, hf', ha', hkey, rfl, ?_, ?_, ?_, fun _ => hna,
        fun e he => absurd he (Nat.not_lt_zero e), hnb⟩
      · show D.toNat = ConLecheX86.Hand.Prove.Store.HotSeq.slotSeq ls.img.tapp (pack f' a') 0
        exact hdx
      · rfl
      · show (BitVec.setWidth 64 v).toNat = ls.img.tapp.slot (ConLecheX86.Hand.Prove.Store.HotSeq.slotSeq ls.img.tapp (pack f' a') 0)
        rw [hslot]
    · exact hsa2
    · exact harea'.guard (slack := 0) (by have := harea'.1; omega)
    · intro ra' a2 s' h1 h2 h3 h4 h5 hm'
      exact Runs.done (Or.inl (go_exh (by rw [h1]; exact GiveUp.exhausted) (h2.trans h14) (h3.trans h15) h4 (kept_trans hkept h5)
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))
    · intro s2 st' img' hrun hok' hgr
      have hls2 := LS.OK.ofMk (v := .app f' a') hls ⟨hf', ha'⟩ hrun hok' (H.callees.keep.app hrun hls.img hok' hgr hls.vok) hls.vacc hgr (fun w hw => absurd hw (List.not_mem_nil))
      have hspec := ConLecheX86.Link.mkApp2_spec hls.img.wf hef hea hrun
      have h32 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := by
        have hdr : (st'.decodeE s2.regs.rax.toBitVec.toNat).isSome := by rw [hspec.2.2]; rfl
        exact (ConLecheX86.Prove.Store.kid_facts2 hok' hdr).2.2
      xrun hk
      refine X86WP.Loop.exit_cut (C := cuts V N x R ra t) (.aout s2.regs.rax.toBitVec.toNat ⟨st', img', ls.vi, ls.lxws⟩) rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
      case pre => exact ⟨frame_mv hF0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hcont _ _ hrun, rfl, h32, hls2⟩
      case mem => show SepProp.Satisfies (Mem3 x R ra t _) m; rw [mem3_fr hsp, ← h15, ← h14, hYv, hKv, hsplit]; xsep hm
      case meas => show 1 < 22; decide

end ConLecheX86.Hand.Prove.F5c.ILPX.App3
