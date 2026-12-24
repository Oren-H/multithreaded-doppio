import ConLecheX86.F2.Prove.F1.PsLines2MaskLn
import ConLecheX86.F2.Prove.F1.PsLines2CstMem
import ConLecheX86.F2.Prove.F1.PsLines2CstMk

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_head win_join win_sub adr lineInv_in rd_sub)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Json (NumberText)
open ConLeche.Frontend (ExprRec)

open ConLecheX86.F2.Prove.F1.Masks (NTab Covers NamesOf lmask)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

open ConLecheX86.Prove.F1.Apply (any_absorb any_frame)

set_option maxHeartbeats 800000 in
theorem cr_lend {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64)
    (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g0 : Rd) {T : MachineState → Prop}
    (hll : ∀ hs, (ConLecheX86.F2.Prove.Store.mkLListVC V hs).Meets dc (Kraken.Labels.label! "st_mk_llist"))
    (hgen : GenH lgMask room dc x R ra t j p q T) (hendT : EndC R t T) (J : Nat) (sN sU : List UInt8) (n : Nat) (us : List Nat)
    (ws : List (BitVec 32)) (km : BitVec 32) :
    (ccuts room dc x R ra t j p q g0).Region (fun st => Runs st.pc st.data T) (.lend J sN sU n us ws km) := by
  xenter hk
  obtain ⟨hI, hsU, hdx⟩ := hpre
  obtain ⟨hCs, wK, hsN, hn, h8, h9, hus, hsi, hle32, hws, htk, hcov⟩ := hI
  obtain ⟨g1, hg1⟩ : ∃ g1 : Rd, g1 = { g0 with w20 := nmAt q.ids n, macc := km } := ⟨_, rfl⟩
  have hw20 : g1.w20 = nmAt q.ids n := by rw [hg1]
  have hacc1 : g1.macc = km := by rw [hg1]
  rw [← hacc1] at hcov
  rw [← hg1] at hCs
  have hCs0 := hCs
  obtain ⟨hL, hj, h10⟩ := hCs
  have hL0 := hL
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hbp, hjl, hlm, hok, hacc, hgr, hkp, hid, hLA, hrL, hrN, hstk, hdc, hst⟩, hbx, h11, hpred⟩ := hL
  have hLlt := hLA.2.2.2
  have hroom := wK.room hLA hj
  obtain ⟨d, d1, d2, hn3, hn9, hoff, hie, hfn, hsound⟩ := hpred.sound
  have h10' : s.regs.r10.toBitVec = BitVec.ofNat 64 d - 8#64 := by
    rw [h10, hoff, sext_off hn3 hn9]
  have k0 : RdOK s.regs.rdx.toBitVec 8 := RdOK.within hrL (by rw [hdx, off_toNat (by omega)]; omega)
  have hA := own_adr (m := off x.ls j + J) (n := d) (o := 7) hdx h10' (by omega)
  have k1 : RdOK (s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 7#64) 8 := RdOK.within hrL (by rw [hA, off_toNat (by omega)]; omega)
  have hB := own_adr (m := off x.ls j + J) (n := d) (o := 15) hdx h10' (by omega)
  have k2 : RdOK (s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 15#64) 2 := RdOK.within hrL (by rw [hB, off_toNat (by omega)]; omega)
  have hJlen : J = (cPre sN).length + (sU ++ [0x5D]).length := by rw [← wK.len, List.length_append]
  generalize hdl : (sU ++ [0x5D]).length = dl at hJlen
  have hcx : s.regs.rdx.toBitVec - s.regs.r8.toBitVec = BitVec.ofNat 64 dl := by
    rw [hdx, hJlen, ← Nat.add_assoc, ← adr (n := off x.ls j + (cPre sN).length) rfl dl, h8, X86WP.bv_add_sub_cancel_left]
  have hwT : RdTabAcc s.regs.r14.toBitVec := by rw [h14]; exact PAcc_tab hacc
  have a1 : WrOK (s.regs.r14.toBitVec + 2424864#64) 8 := rdTab_wr hwT 2424864 8 (by decide) (by decide)
  have a2 : WrOK (s.regs.r14.toBitVec + 2424872#64) 8 := rdTab_wr hwT 2424872 8 (by decide) (by decide)
  have a3 : WrOK (s.regs.r14.toBitVec + 2424880#64) 8 := rdTab_wr hwT 2424880 8 (by decide) (by decide)
  have a4 : RdOK (s.regs.r14.toBitVec + 2424888#64) 8 := rdTab_rd hwT 2424888 8 (by decide) (by decide)
  have a5 : RdOK (s.regs.r14.toBitVec + 2424896#64) 128 := rdTab_rd hwT 2424896 128 (by decide) (by decide)
  obtain ⟨hsr, hsw⟩ := id hstk
  rw [hsp] at hsr hsw
  have hhs : ws = us.map (lvAt q.ids) ++ ws.drop us.length := by rw [← htk, List.take_append_drop]
  have hml : (us.map (lvAt q.ids)).length = us.length := List.length_map _
  have hdr : us.length + (ws.drop us.length).length = 32 := by rw [List.length_drop]; omega
  have hout : ∀ (s' : MachineData) (X1 : SepProp) (m : DataMem), X1 ⊢ memRegion (t.regs.r14.toBitVec + 2424864#64) 8 →
      LoopRegs lgMask room dc x t j p q g1 s' →
      Satisfies (ConLecheX86.Prove.Store.pointsToWords32 (t.regs.r14.toBitVec + 2424896#64) (us.map (lvAt q.ids)) ∗
        X86WP.Heap.pointsToWords32 (t.regs.r14.toBitVec + 2424896#64 + BitVec.ofNat 64 (4 * us.length)) (ws.drop us.length) ∗
        memRegion (t.regs.r14.toBitVec + 2424860#64) 4 ∗ X1 ∗ memRegion (t.regs.r14.toBitVec + 2424872#64) 8 ∗
        memRegion (t.regs.r14.toBitVec + 2424880#64) 8 ∗ RdC t.regs.r14.toBitVec g1 ∗ LoopF dc x R ra t q g1 s'.regs.rsp.toBitVec) m →
      Runs (Kraken.Labels.label! "ps_lines__gen") { s' with dmem := m } T := fun s' X1 m hX h hm =>
    hgen g1 _ (h.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) (Satisfies.mono
      (lend_out (hs := us.map (lvAt q.ids)) (rest := ws.drop us.length) (by rw [hml]; exact hdr) hX (entails_refl _) (entails_refl _))
      (by rw [hml]; exact hm))
  have hP : LoopMemB dc x R ra t q g1 ws s.regs.rsp.toBitVec =
      (ConLecheX86.Prove.Store.pointsToWords32 (t.regs.r14.toBitVec + 2424896#64) (us.map (lvAt q.ids)) ∗
        X86WP.Heap.pointsToWords32 (t.regs.r14.toBitVec + 2424896#64 + BitVec.ofNat 64 (4 * us.length)) (ws.drop us.length) ∗
        memRegion (t.regs.r14.toBitVec + 2424860#64) 4 ∗ memRegion (t.regs.r14.toBitVec + 2424864#64) 8 ∗
        memRegion (t.regs.r14.toBitVec + 2424872#64) 8 ∗ memRegion (t.regs.r14.toBitVec + 2424880#64) 8 ∗
        RdC t.regs.r14.toBitVec g1 ∗ LoopF dc x R ra t q g1 s.regs.rsp.toBitVec) := by
    have h1 := X86WP.Heap.WordList.words32_append (t.regs.r14.toBitVec + 2424896#64) (us.map (lvAt q.ids)) (ws.drop us.length)
    rw [← hhs, hml, words32_same (us.map (lvAt q.ids))] at h1
    unfold LoopMemB
    rw [h1, rdB_saved]
    simp only [SepProp.sepConj_assoc]
  rw [← hg1, hP]
  clear hP hmem
  simp only [LoopF] at hout ⊢
  rw [← h14] at hout ⊢
  xstep 4
  refine wpS_rd2 (rd_at (L := x.L) (a := x.base) (off x.ls j + J) .W64 (by xent) (by simp only [Width.bytes]; omega) hdx) (fun r0 => ?_)
  xstep 2
  · exact exit_end fun m hm => hout _ _ m (pointsTo64_memRegion _ _) (CsIn.same hCs0).1 (by xsep hm)
  rename_i c1
  clear r0
  refine wpS_rd2 (rd_at (L := x.L) (a := x.base) (off x.ls j + J + (7 + d - 8)) .W64 (by xent) (by simp only [Width.bytes]; omega) hA) (fun r0 => ?_)
  xstep 2
  · exact exit_end fun m hm => hout _ _ m (pointsTo64_memRegion _ _) (CsIn.same hCs0).1 (by xsep hm)
  rename_i c2
  clear r0
  refine wpS_rd2 (rd_at (L := x.L) (a := x.base) (off x.ls j + J + (15 + d - 8)) .W16 (by xent) (by simp only [Width.bytes]; omega) hB) (fun r0 => ?_)
  xstep 2
  · exact exit_end fun m hm => hout _ _ m (pointsTo64_memRegion _ _) (CsIn.same hCs0).1 (by xsep hm)
  rename_i c3
  clear r0 hout
  obtain ⟨sI, hsI, hline, h32, hoff1⟩ := own_line wK hLA hj hn3 hn9 hie hsound (c1.trans hbp) c2
    (by rw [show off x.ls j + J + (7 + d) = off x.ls j + J + (15 + d - 8) by omega]; exact c3)
  xstep 5
  have hsa' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec q.img := by rw [h14, h15]; exact hacc.1
  have hva' : V.acc s.regs.r14.toBitVec q.vi := by rw [h14]; exact hacc.2.1
  have hto : (us.map (lvAt q.ids)).map (·.toNat) = lvHs p us := by
    unfold lvHs
    rw [List.map_map]
    apply List.map_congr_left
    intro u hu
    simp only [Function.comp, Array.getElem?_eq_getElem (hus u hu), Option.getD_some]
    exact hok.1.lv.cell u (hus u hu)
  simp only [PCells, toW]
  rw [← h15]
  xcallHe (hll (us.map (lvAt q.ids))) with (⟨p.st, q.img, q.vi⟩ : MkArgs2 V) (frame := F)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.mkLListVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hacc =>
    refine ⟨hsa', hva', ?_⟩
    show RdOK (s.regs.r14.toBitVec + 2424896#64) (4 * (us.map (lvAt q.ids)).length)
    exact a5.within (by rw [BitVec.sub_self, BitVec.toNat_zero, hml]; omega)
  case hstk => exact stk_call2 hsp hstk hdc
  case hargs =>
    refine ⟨hok.1.st, hok.2.1, ?_, ?_⟩
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
      rw [hok.1.lv.cell u (hus u hu)]
      exact hok.1.lvDec _ (Array.getElem_mem (hus u hu))
    · show s.regs.rsi.toBitVec.toNat = (us.map (lvAt q.ids)).length
      rw [hsi, hml, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  case hend =>
    intro ra' a' s' hends hm'
    refine Runs.done (Or.inl (hendT a' s' ⟨Or.inr (Or.inr hends.1), hends.2.2.1.trans h14, hends.2.2.2.1.trans h15, hends.2.2.2.2.1,
      Kept.trans' hkept hends.2.2.2.2.2⟩ ?_))
    iterate 21 replace hm' := any_absorb hm'
    exact hm'
  case hret =>
    intro s1 _
    refine ConLecheX86.Prove.F1.PaBVar.wpS_open3 (fun st1 img1 vi1 hφ => ?_)
    obtain ⟨hmk, hok1, hvok1, hva1, hgr1, -⟩ := hφ
    simp only [afterCall] at hmk
    rw [hto] at hmk
    obtain ⟨hX, hdec⟩ := lvs_made hok.1 hus hmk
    have hix := lvs_index hok.1 hus hmk
    have hl32 := ConLecheX86.F2.Prove.F1.PaConst.lt32_of_decodeLs2 hok1 (h := s1.regs.rax.toBitVec.toNat)
      (by obtain ⟨lus, h⟩ := hdec; rw [h]; rfl)
    have hv32 : (BitVec.setWidth 32 s1.regs.rax.toBitVec).toNat = s1.regs.rax.toBitVec.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hl32]
    have hsi1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = s1.regs.rax.toBitVec.toNat := by
      rw [BitVec.toNat_setWidth, hv32, Nat.mod_eq_of_lt (by omega)]
    have hcl : CstL room x t.regs.r14.toBitVec j p q n us s1.regs.rax.toBitVec.toNat st1 img1 vi1 :=
      ⟨cst_step hj hsN hsU hsI (by rw [hline]; simp only [List.append_assoc]), h32, hn, hus, hmk, hX, hdec, hl32, hok1, hvok1,
        by rw [← h14]; exact hva1, hgr1⟩
    have hbx' : s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 17#64 = x.base + BitVec.ofNat 64 (off x.ls (j + 1)) := by
      rw [own_adr (m := off x.ls j + J) (n := d) (o := 17) hdx h10' (by omega), hoff1]; congr 2; omega
    have hlg := lgMask_ext (p := p) (es := p.exprs) hok.1.st.wf hok1.wf hX q.ids.tab
    have hcl' : Covers q.ids.tab g1.macc (NamesOf st1 s1.regs.rax.toBitVec.toNat) := by
      have hall : ∀ h ∈ lvHs p us, (p.st.decodeL h).isSome := by
        intro h hh
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hh
        simp only [Array.getElem?_eq_getElem (hus u hu), Option.getD_some]
        exact hok.1.lvDec _ (Array.getElem_mem _)
      refine lcov_list hok.1.st.wf hall hmk fun h hh => ?_
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hh
      simp only [Array.getElem?_eq_getElem (hus u hu), Option.getD_some]
      have hc := hcov u hu
      rwa [show (lvAt q.ids u).toNat = p.levels[u]'(hus u hu) from hok.1.lv.cell u (hus u hu)] at hc
    have hC1 : ∀ s' : MachineData, s'.regs.rsp = s.regs.rsp → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = s.df →
        Kept s s' → s'.regs.rbp = s.regs.rbp →
        LoopCore (fun _ => lgMask { p with st := st1 }) room dc x t j p q { g1 with cnt := 0#64 } s' := fun s' e1 e2 e3 e4 e5 e6 =>
      ((hL0.1.scr g1.w20 0#64).lg (LG' := fun _ => lgMask { p with st := st1 }) hlg).same e1 e2 e3 e4 e5 e6
    have hlen : ∀ hj : j < x.ls.length, (x.ls[j]).length + 1 = J + (7 + d + 2) := fun hj => by have := off_succ hj; omega
    have hJ17 : 17 ≤ J := by
      rw [← wK.len]; simp only [cPre, kConst, List.length_append, List.length_cons]; omega
    have hcz : ∀ g : Rd, g.cnt = 0#64 → CstCnt x j p q g st1 img1 := fun g h =>
      ⟨by show CntOK _ _ _ _ _ _ _ g.cnt; rw [h]; exact CntOK.zero .., fun hj => by rw [hlen hj]; omega, fun h0 => by
        rw [h] at h0; exact absurd h0 (by decide)⟩
    simp only [RdC]
    xstep 5
    ·
      xcut (.mk { g1 with cnt := 0#64 } n us s1.regs.rax.toBitVec.toNat st1 img1 vi1)
      · exact ⟨hC1 _ rfl rfl rfl hdf.symm ⟨rfl, rfl, rfl, rfl⟩ rfl, hcl', hj, hcl, hpred.mid, hbx', by rw [← hw20], hsi1, hcz _ rfl⟩
      · refine Satisfies.mono (lend_out (hs := us.map (lvAt q.ids)) (rest := ws.drop us.length) (by rw [hml]; exact hdr)
          (pointsTo64_memRegion _ (s.regs.rdx.toBitVec - s.regs.r8.toBitVec)) (pointsTo64_memRegion _ s.regs.r8.toBitVec)
          (pointsTo64_memRegion _ s.regs.r9.toBitVec)) ?_
        rw [hml]
        simp only [RdC, LoopF, PCells, toW]
        rw [← h14, ← h15]
        xsep hm
    ·
      have hln : g1.lim = 8#64 ∧ dl ≤ 8 := by
        have h := (by assumption : g1.lim.ult (s.regs.rdx.toBitVec - s.regs.r8.toBitVec) = false)
        rw [hcx] at h
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h
        have hp : 1 ≤ dl := by rw [← hdl, List.length_append]; simp
        rcases hst.lim with h0 | h0 <;> rw [h0] at h <;> simp only [BitVec.toNat_ofNat] at h
        · omega
        · exact ⟨h0, by omega⟩
      have hsl := slot_lt (k := 10) (by decide) (win x.L (off x.ls j + (cPre sN).length))
      have hlk : g1.kl.length = 1024 := hst.lst.lk
      have hlv : g1.vl.length = 2048 := hst.lst.lv
      have hlm : g1.ml.length = 1024 := hst.lst.lm
      have h9n : s.regs.r9.toBitVec.toNat = slot 10 (win x.L (off x.ls j + (cPre sN).length)) := by
        rw [h9, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hla := listAt_of_pre wK hsU
      rw [hdl] at hla
      obtain ⟨hgood, hne0⟩ := lgList_put (p := p) (st' := st1) (v := BitVec.setWidth 32 s1.regs.rax.toBitVec) (by omega) hln.2 hla hus
        (by rw [hv32]; exact hix)
      have htab := (hst.lst.mono hlg).put (by decide) hne0 (m := g1.macc) ⟨hgood, by rw [hv32]; exact hcl'⟩
      have hcn : BitVec.setWidth 32 (s.regs.rdx.toBitVec - s.regs.r8.toBitVec) = BitVec.ofNat 32 dl := by
        rw [hcx]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      have k8 : RdOK s.regs.r8.toBitVec 8 := RdOK.within hrL (by rw [h8, off_toNat (by omega)]; omega)
      have hwT : RdTabAcc s.regs.r14.toBitVec := by rw [h14]; exact PAcc_tab hacc
      have b1 : WrOK (s.regs.r14.toBitVec + s.regs.r9.toBitVec * 8#64 + 2359296#64) 8 := by
        rw [tab_adr h9n 8 2359296 (by omega) (by decide)]; exact rdTab_wr hwT _ 8 (by omega) (by omega)
      have b2 : WrOK (s.regs.r14.toBitVec + s.regs.r9.toBitVec * 8#64 + 2392068#64) 4 := by
        rw [tab_adr h9n 8 2392068 (by omega) (by decide)]; exact rdTab_wr hwT _ 4 (by omega) (by omega)
      have b3 : WrOK (s.regs.r14.toBitVec + s.regs.r9.toBitVec * 8#64 + 2392064#64) 4 := by
        rw [tab_adr h9n 8 2392064 (by omega) (by decide)]; exact rdTab_wr hwT _ 4 (by omega) (by omega)
      have b4 : WrOK (s.regs.r14.toBitVec + s.regs.r9.toBitVec * 4#64 + 3129344#64) 4 := by
        rw [tab_adr h9n 4 3129344 (by omega) (by decide)]; exact mkTab_wr hwT _ 4 (by omega) (by omega)
      have b5 : RdOK (s.regs.r14.toBitVec + 4032#64) 4 := RdOK.of_wr (macc_ok (by rw [h14]; exact hacc.1.state))
      clear hwT
      simp only [MkCells]
      xstep 2
      refine wpS_rd2 (rd_at (L := x.L) (a := x.base) (off x.ls j + (cPre sN).length) .W64 (by xent) (by simp only [Width.bytes]; omega) h8)
        (fun r2 => ?_)
      xstep 1
      refine wpS_wr2 (wr64_place (a := s.regs.r14.toBitVec + 2359296#64) (ws := g1.kl)
        (j := slot 10 (win x.L (off x.ls j + (cPre sN).length))) (v := win x.L (off x.ls j + (cPre sN).length))
        (ea := s.regs.r14.toBitVec + s.regs.r9.toBitVec * 8#64 + 2359296#64) (by xent)
        (tab_place h9n 8 2359296 2359296 _ (by omega) (by decide) (by omega)) (by omega)) (fun w1 => ?_)
      xstep 1
      refine wpS_wr2 (wr32_place (a := s.regs.r14.toBitVec + 2392064#64) (ws := g1.vl)
        (j := 2 * slot 10 (win x.L (off x.ls j + (cPre sN).length))) (v := BitVec.setWidth 32 s1.regs.rax.toBitVec)
        (ea := s.regs.r14.toBitVec + s.regs.r9.toBitVec * 8#64 + 2392064#64) (by xent)
        (tab_place h9n 8 2392064 2392064 _ (by omega) (by decide) (by omega)) (by omega) (by omega)) (fun w2 => ?_)
      xstep 1
      refine wpS_wr2 (wr32_place (a := s.regs.r14.toBitVec + 2392064#64)
        (ws := g1.vl.set (2 * slot 10 (win x.L (off x.ls j + (cPre sN).length))) (BitVec.setWidth 32 s1.regs.rax.toBitVec))
        (j := 2 * slot 10 (win x.L (off x.ls j + (cPre sN).length)) + 1) (v := BitVec.setWidth 32 (s.regs.rdx.toBitVec - s.regs.r8.toBitVec))
        (ea := s.regs.r14.toBitVec + s.regs.r9.toBitVec * 8#64 + 2392068#64) (by xent)
        (tab_place h9n 8 2392068 2392064 _ (by omega) (by decide) (by omega)) (by rw [List.length_set]; omega) (by omega)) (fun w3 => ?_)
      xstep 2
      refine wpS_wr2 (wr32_place (a := s.regs.r14.toBitVec + 3129344#64) (ws := g1.ml)
        (j := slot 10 (win x.L (off x.ls j + (cPre sN).length))) (v := g1.macc)
        (ea := s.regs.r14.toBitVec + s.regs.r9.toBitVec * 4#64 + 3129344#64) (by xent)
        (tab_place h9n 4 3129344 3129344 _ (by omega) (by decide) (by omega)) (by omega) (by omega)) (fun w4 => ?_)
      xrun hk stops ["ps_lines__cst_mk"]
      xcut (.mk { g1 with cnt := 0#64, kl := g1.kl.set (slot 10 (win x.L (off x.ls j + (cPre sN).length))) (win x.L (off x.ls j + (cPre sN).length)),
                          vl := (g1.vl.set (2 * slot 10 (win x.L (off x.ls j + (cPre sN).length))) (BitVec.setWidth 32 s1.regs.rax.toBitVec)).set
                            (2 * slot 10 (win x.L (off x.ls j + (cPre sN).length)) + 1) (BitVec.ofNat 32 dl),
                          ml := g1.ml.set (slot 10 (win x.L (off x.ls j + (cPre sN).length))) g1.macc } n us s1.regs.rax.toBitVec.toNat st1 img1 vi1)
      · refine ⟨?_, hcl', hj, hcl, hpred.mid, hbx', by rw [← hw20], hsi1, hcz _ rfl⟩
        refine LoopCore.put (g := { g1 with cnt := 0#64 }) ?_ (by show g1.lim ≠ _; rw [hln.1]; decide) htab
        exact hC1 _ rfl rfl rfl hdf.symm ⟨rfl, rfl, rfl, rfl⟩ rfl
      · refine Satisfies.mono (lend_out (hs := us.map (lvAt q.ids)) (rest := ws.drop us.length) (by rw [hml]; exact hdr)
          (pointsTo64_memRegion _ (s.regs.rdx.toBitVec - s.regs.r8.toBitVec)) (pointsTo64_memRegion _ s.regs.r8.toBitVec)
          (pointsTo64_memRegion _ s.regs.r9.toBitVec)) ?_
        rw [hml]
        simp only [RdC, MkCells, LoopF, PCells, toW]
        rw [← h14, ← h15]
        rw [hcn] at hm
        xsep hm

end ConLecheX86.F2.Prove.F1.PsLines2
