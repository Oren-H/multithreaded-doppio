import ConLecheX86.Prove.F1.PaIndResCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
  ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1 (end_mem)

namespace ConLecheX86.Prove.F1.PaIndRes

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Apply

variable [XHost]

set_option maxHeartbeats 1000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (iresC.Outcome 32 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hal, hargs, hacc, hstk⟩ := hpre
  have hsw : WrOK (s.regs.rsp.toBitVec - 32#64) 40 := hstk.2
  have hLR : RdOK s.regs.rdi.toBitVec 96 := by rw [hdi]; exact hacc.2.2.2.1
  have hLRl : x.LR.length = 12 := hargs.1
  simp only [iresC, Cells, MachineData.noMem]
  rw [← h14, ← hdi]
  xrun hk
  xcut (.ty 0)
  · refine ⟨⟨?_, hdi, h13, h14, h15, hdf, hkept, hargs, hacc, ?_, ?_⟩, Nat.zero_le _, Done.zero, ?_, ?_⟩
    · show s.regs.rsp.toBitVec - 24#64 = t.regs.rsp.toBitVec - 24#64
      rw [hsp]
    · rw [← hsp]; exact hstk
    · rw [← hsp]; exact hal
    · simpa using hargs.2.1
    · simpa using hargs.2.2.1
  · rw [IWs_zero, LWs_zero]
    simp only [LoopMem, Cells]
    have e1 : s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e2 : s.regs.rsp.toBitVec - 24#64 + 16#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e3 : s.regs.rsp.toBitVec - 24#64 + 8#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e4 : s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e1, e2, e3, e4, ← hbx, ← hbp, ← h12, ← h14, ← hdi]
    xsep hm
  · lia

set_option maxHeartbeats 4000000 in
theorem r_ty {k0 : Nat} (hk : XInfixAt code k0) (hrl : rlW.Meets 0 (Kraken.Labels.label! "pa_rlist"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (k : Nat) :
    (cuts x R ra t).Region (iresC.Outcome 32 x R ra t) (.ty k) := by
  xenter hk
  obtain ⟨⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal⟩, hkT, hD, hbx, hbp⟩ := hpre
  have hargs0 := hargs
  obtain ⟨hLRl, hL2, hL3, hL4, hL5, hL6, hL7, hT, hC, hR, hU, hLay, hnm, hex, hcap, hiw, hlw, hrw⟩ := hargs0
  have hacc0 := hacc
  obtain ⟨hS, hNM, hEX, hLR, hIB, hLB, hRB⟩ := hacc0
  rw [← h14] at hS
  rw [← h12] at hLR
  have hcl := hnm.len
  have hcle := hex.len
  simp only [LoopMem, Cells, IdCells]
  rw [← h14, ← h12]
  by_cases hkk : k = x.tys.length
  · subst hkk
    have hbp0 : s.regs.rbp.toBitVec = 0#64 := by rw [hbp, Nat.sub_self]
    have F := fun (_ : Unit) => And.intro hsp <| And.intro h12 <| And.intro h13 <| And.intro h14 <| And.intro h15 <|
      And.intro hdf <| And.intro hkept <| And.intro hargs <| And.intro hacc <| And.intro hstk <| And.intro hal <|
      And.intro hD <| And.intro hL4 hL5
    have G := hLRl
    clear hsp h12 h13 h14 h15 hdf hkept hargs hacc hstk hal hkT hD hbx hbp hLRl hL2 hL3 hL4 hL5 hL6 hL7 hT hC hR hU
      hLay hnm hex hcap hiw hlw hrw hNM hEX hIB hLB hRB hcl hcle
    xstep 3
    rotate_left
    · exfalso; rename_i hb; simp [hbp0] at hb
    clear hbp0
    xrun hk
    xcut (.ct 0)
    · obtain ⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal, hD, hL4, hL5⟩ := F ()
      exact ⟨⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal⟩, Nat.zero_le _, hD,
        by simpa using hL4, by simpa using hL5, rfl, rfl, rfl, rfl⟩
    · obtain ⟨-, h12, -, h14, -⟩ := F ()
      simp only [LoopMem, Cells, IdCells]
      rw [← h14, ← h12]
      xsep hm
    · lia
  · have hkl : k < x.tys.length := by lia
    have hbp0 : s.regs.rbp.toBitVec ≠ 0#64 := by
      rw [hbp]; intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hT.1; lia)] at this
      simp at this; lia
    have hq : x.o + 20 * k + 20 ≤ (IWs x k 0 0).length := by rw [IWs, sel_length]; have := hT.1; lia
    rw [win_split x.ib (IWs x k 0 0) (x.o + 20 * k) 20 hq, ← hbx, iws_blk_ty hLay hkl]
    obtain ⟨blk, hblk⟩ : ∃ b, b = (x.IW.drop (x.o + 20 * k)).take 20 := ⟨_, rfl⟩
    rw [← hblk]
    have hbl : blk.length = 20 := by
      rw [hblk, List.length_take, List.length_drop]; have := hT.1; lia
    have hbR : WrOK s.regs.rbx.toBitVec 160 := by
      rw [hbx]; exact hIB.sub _ _ (by have := hT.1; lia)
    have hb : ∀ f, f < 20 → blk.getD f 0#64 = x.iw (x.o + 20 * k + f) := fun f hf => by
      rw [hblk]; exact getD_win hf
    have hl8 : 8 * x.LW.length < 2 ^ 64 := by lia
    have hTk := hT.2 k hkl
    obtain ⟨hcA, offA, hpA, hlA, -⟩ := hTk.all
    obtain ⟨hcC, offC, hpC, hlC, -⟩ := hTk.ctors
    have hpA' : x.iw (x.o + 20 * k + 1) = x.lb + BitVec.ofNat 64 (8 * offA) := hpA
    have hpC' : x.iw (x.o + 20 * k + 3) = x.lb + BitVec.ofNat 64 (8 * offC) := hpC
    have hcA' : (x.iw (x.o + 20 * k + 2)).toNat = x.tys[k].all.length := hcA
    have hcC' : (x.iw (x.o + 20 * k + 4)).toNat = x.tys[k].ctors.length := hcC
    have hoA : LS.off x (.tA k) = offA := by
      show x.offL (x.iw (x.o + 20 * k + 1)) = offA
      rw [hpA']; exact offL_eq hlA hl8
    have hoC : LS.off x (.tC k) = offC := by
      show x.offL (x.iw (x.o + 20 * k + 3)) = offC
      rw [hpC']; exact offL_eq hlC hl8
    have hnA : LS.len x (.tA k) = x.tys[k].all.length := hcA'
    have hnC : LS.len x (.tC k) = x.tys[k].ctors.length := hcC'
    have hwA : LS.off x (.tA k) + LS.len x (.tA k) ≤ x.LW.length := by rw [hoA, hnA]; exact hlA
    have hwC : LS.off x (.tC k) + LS.len x (.tC k) ≤ x.LW.length := by rw [hoC, hnC]; exact hlC
    have F := fun (_ : Unit) => And.intro hsp <| And.intro h12 <| And.intro h13 <| And.intro h14 <| And.intro h15 <|
      And.intro hdf <| And.intro hkept <| And.intro hargs <| And.intro hacc <| And.intro hstk <| And.intro hal <|
      And.intro hD <| And.intro hbx <| And.intro hbp <| And.intro hT <| And.intro hLay <| And.intro hnm <|
      And.intro hcap <| And.intro hiw <| And.intro hlw <| And.intro hLB <| And.intro hblk <| And.intro hb <|
      And.intro hwA <| And.intro hwC <| And.intro hpA' <| And.intro hpC' <| And.intro hcA' <| And.intro hcC' <|
      And.intro hoA <| And.intro hoC <| And.intro hnA hnC
    have G := And.intro hbl <| And.intro hcl <| And.intro hcle hcap
    clear hsp h12 h13 h14 h15 hdf hkept hargs hacc hstk hal hD hbx hbp hT hLay hnm hcap hiw hlw hLB hblk hb hwA hwC
      hpA' hpC' hcA' hcC' hoA hoC hnA hnC hkT hLRl hL2 hL3 hL4 hL5 hL6 hL7 hC hR hU hex hrw hLR hIB hRB hcl hcle
      hbl hq hl8 hTk hcA hpA hlA hcC hpC hlC hkk
    xrun hk
    · obtain ⟨-, -, -, h14, h15, hdf, hkept, -⟩ := F ()
      xend; simp only [← SepProp.sepConj_assoc] at hm
      exact Or.inr ⟨⟨GiveUp.decline, h14, h15, hdf, hkept⟩, end_left hm⟩
    have hsh : (blk.getD 13 0#64 ||| blk.getD 11 0#64 ||| blk.getD 12 0#64) >>> 32 = 0#64 := by assumption
    obtain ⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal, hD, hbx, hbp, hT, hLay, hnm, hcap, hiw,
      hlw, hLB, hblk, hb, hwA, hwC, hpA', hpC', hcA', hcC', hoA, hoC, hnA, hnC⟩ := F ()
    xcallHe hrl with (⟨x.m, x.lb, LWs x k 0, LS.off x (.tA k), LS.len x (.tA k), x.p.names⟩ : WArgs)
      (frame := F)
    case hd => lia
    case hmem =>
      simp only [rlW, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, IdCells]
      simp only [BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal =>
      show s.regs.rsp.toBitVec.toNat % 16 = 0
      exact al_call hsp hal
    case hdf => exact hdf
    case hargs =>
      refine ⟨?_, ?_, ?_, hnm.len, hcap, ?_⟩
      · show blk.getD 1 0#64 = x.lb + BitVec.ofNat 64 (8 * LS.off x (.tA k))
        rw [hb 1 (by lia), hoA, hpA']
      · show (blk.getD 2 0#64).toNat = LS.len x (.tA k)
        rw [hb 2 (by lia), hnA, hcA']
      · rw [LWs, sel_length]; exact hwA
      · show LS.len x (.tA k) < 2 ^ 32
        lia
    case hacc =>
      refine ⟨hS, hNM, ?_⟩
      show WrOK (x.lb + BitVec.ofNat 64 (8 * LS.off x (.tA k))) (8 * LS.len x (.tA k))
      exact hLB.sub _ _ (by lia)
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8)
      rw [slot_call hsp]
      exact stk32 hstk
    case hend =>
      intro ra' a' s' hends hm'
      simp only [← SepProp.sepConj_assoc] at hm'
      exact Runs.done (Or.inl (Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1,
        kept_trans hkept hends.2.2.2.2⟩, end_left hm'⟩))
    case hret =>
      intro s' _
      simp only [rlW]
      refine wpS_pure (fun hφ => ?_)
      have hA := win_bound (free_tA hLay hkl) hφ
      simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64, BitVec.sub_zero,
        memRegion_zero, SepProp.emp_sepConj, IdCells]
      rw [LWs, out_sel hwA (free_tA hLay hkl)]
      have FA := fun (_ : Unit) => hA
      clear hA hφ hsp h12 h13 h14 h15 hdf hkept hargs hacc hstk hal hD hbx hbp hT hLay hnm hcap hiw hlw hLB hblk hb
        hwA hwC hpA' hpC' hcA' hcC' hoA hoC hnA hnC
      xrun hk
      obtain ⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal, hD, hbx, hbp, hT, hLay, hnm, hcap, hiw,
        hlw, hLB, hblk, hb, hwA, hwC, hpA', hpC', hcA', hcC', hoA, hoC, hnA, hnC⟩ := F ()
      xcallHe hrl with (⟨x.m, x.lb, sel (rsN x) (rsE x)
        (fun j => lmask x k 0 j ∨ win (LS.off x (LS.tA k)) (LS.len x (LS.tA k)) j) (fun _ => False) x.LW,
        LS.off x (.tC k), LS.len x (.tC k), x.p.names⟩ : WArgs) (frame := F2)
      case hd => lia
      case hmem =>
        simp only [rlW, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, IdCells]
        simp only [BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
        xent
      case hal =>
        show s.regs.rsp.toBitVec.toNat % 16 = 0
        exact al_call hsp hal
      case hdf => rfl
      case hargs =>
        refine ⟨?_, ?_, ?_, hnm.len, hcap, ?_⟩
        · show blk.getD 3 0#64 = x.lb + BitVec.ofNat 64 (8 * LS.off x (.tC k))
          rw [hb 3 (by lia), hoC, hpC']
        · show (blk.getD 4 0#64).toNat = LS.len x (.tC k)
          rw [hb 4 (by lia), hnC, hcC']
        · rw [sel_length]; exact hwC
        · show LS.len x (.tC k) < 2 ^ 32
          lia
      case hacc =>
        refine ⟨hS, hNM, ?_⟩
        show WrOK (x.lb + BitVec.ofNat 64 (8 * LS.off x (.tC k))) (8 * LS.len x (.tC k))
        exact hLB.sub _ _ (by lia)
      case hstk =>
        show StackAt 0 (s.regs.rsp.toBitVec - 8)
        rw [slot_call hsp]
        exact stk32 hstk
      case hend =>
        intro ra' a' s'' hends hm'
        simp only [← SepProp.sepConj_assoc] at hm'
        exact Runs.done (Or.inl (Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1,
          kept_trans hkept (kept_trans ⟨rfl, rfl, rfl, rfl⟩ hends.2.2.2.2)⟩, end_left hm'⟩))
      case hret =>
        intro s'' _
        simp only [rlW]
        refine wpS_pure (fun hφ2 => ?_)
        have hCb := win_bound (free_tC hLay hkl) hφ2
        simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64, BitVec.sub_zero,
          memRegion_zero, SepProp.emp_sepConj, IdCells]
        rw [out_sel hwC (free_tC hLay hkl), lws_succ_t]
        have FC := fun (_ : Unit) => hCb
        clear hCb hφ2 hsp h12 h13 h14 h15 hdf hkept hargs hacc hstk hal hD hbx hbp hT hLay hnm hcap hiw hlw hLB hblk
          hb hwA hwC hpA' hpC' hcA' hcC' hoA hoC hnA hnC
        xstep 4
        · obtain ⟨-, -, -, h14, h15, hdf, hkept, -⟩ := F ()
          xend; simp only [← SepProp.sepConj_assoc] at hm
          exact Or.inr ⟨⟨by first | exact ConLecheX86.Prove.Exit.GiveUp.reject | exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, rfl, hkept⟩, end_left hm⟩
        have hn1 : (blk.getD 10 0#64).toNat < x.m.cap := by
          have h : (blk.getD 10 0#64).ult (BitVec.ofNat 64 x.m.cap) = true := by assumption
          simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h; lia
        have hi4 : ((blk.getD 10 0#64) * 4#64).toNat = 4 * (blk.getD 10 0#64).toNat := PaLps.mul4_toNat (by lia)
        have G1 := And.intro hn1 hi4
        clear hn1 hi4
        xstep 8
        · obtain ⟨-, -, -, h14, h15, hdf, hkept, -⟩ := F ()
          xend; simp only [← SepProp.sepConj_assoc] at hm
          exact Or.inr ⟨⟨GiveUp.reject, h14, h15, by first | exact hdf | rfl, hkept⟩, end_left hm⟩
        all_goals have hz4 := bnd_of G1.2 G1.1 (by assumption)
        · obtain ⟨-, -, -, h14, h15, hdf, hkept, -⟩ := F ()
          xend; simp only [← SepProp.sepConj_assoc] at hm
          exact Or.inr ⟨⟨by first | exact ConLecheX86.Prove.Exit.GiveUp.reject | exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, rfl, hkept⟩, end_left hm⟩
        have hs14 : ∀ v, (blk.set 10 v).getD 14 0#64 = blk.getD 14 0#64 := fun v => by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_set]; simp
        rw [hs14]
        have hn2 : (blk.getD 14 0#64).toNat < x.m.cap := by
          have h : ((blk.set 10 (BitVec.setWidth 64 (x.m.nm.cells.getD (BitVec.toNat (blk.getD 10 0#64 * 4#64) / 4)
            0#32))).getD 14 0#64).ult (BitVec.ofNat 64 x.m.cap) = true := by assumption
          rw [hs14] at h
          simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h; lia
        have hi5 : ((blk.getD 14 0#64) * 4#64).toNat = 4 * (blk.getD 14 0#64).toNat := PaLps.mul4_toNat (by lia)
        have G2 := And.intro hn2 hi5
        clear hn2 hi5
        xrun hk
        · obtain ⟨-, -, -, h14, h15, hdf, hkept, -⟩ := F ()
          xend; simp only [← SepProp.sepConj_assoc] at hm
          exact Or.inr ⟨⟨GiveUp.reject, h14, h15, by first | exact hdf | rfl, hkept⟩, end_left hm⟩
        all_goals have hz5 := bnd_of G2.2 G2.1 (by assumption)
        obtain ⟨hn1, hi4⟩ := G1
        obtain ⟨hn2, hi5⟩ := G2
        have hA := FA ()
        have hCb := FC ()
        xcut (.ty (k + 1))
        · obtain ⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal, hD, hbx, hbp, hT, hLay, hnm, hcap,
            hiw, hlw, hLB, hblk, hb, hwA, hwC, hpA', hpC', hcA', hcC', hoA, hoC, hnA, hnC⟩ := F ()
          obtain ⟨h1312, h12'⟩ := shr32_or hsh
          obtain ⟨h13', h11'⟩ := shr32_or h1312
          refine ⟨⟨hsp, h12, h13, h14, h15, rfl, hkept, hargs, hacc, hstk, hal⟩, hkl,
            Done.sty hD hA hCb ?_ ?_ ?_, ?_, ?_⟩
          · rw [← hb 10 (by lia)]; exact hz4
          · rw [← hb 14 (by lia)]; exact hz5
          · rw [← hb 13 (by lia), ← hb 11 (by lia), ← hb 12 (by lia)]
            exact ⟨shr32_lt h13', shr32_lt h11', shr32_lt h12'⟩
          · rw [hbx]; exact add_ofNat8 _ _ _ _ (by lia)
          · rw [hbp, dec_ofNat (by lia) (by have := hT.1; lia)]; congr 1
        · obtain ⟨-, h12, -, h14, -, -, -, -, -, -, -, -, hbx, -, hT, hLay, -, -, -, -, -, hblk, hb, -⟩ := F ()
          have hv1 : BitVec.setWidth 64 (x.m.nm.cells.getD (BitVec.toNat (blk.getD 10 0#64 * 4#64) / 4) 0#32) =
              rsN x (x.IW.getD (x.o + 20 * k + 10) 0#64) := by
            rw [hi4, show 4 * (blk.getD 10 0#64).toNat / 4 = (blk.getD 10 0#64).toNat by lia, hb 10 (by lia)]
            rfl
          have hv2 : BitVec.setWidth 64 (x.m.ex.cells.getD (BitVec.toNat (blk.getD 14 0#64 * 4#64) / 4) 0#32) =
              rsE x (x.IW.getD (x.o + 20 * k + 14) 0#64) := by
            rw [hi5, show 4 * (blk.getD 14 0#64).toNat / 4 = (blk.getD 14 0#64).toNat by lia, hb 14 (by lia)]
            rfl
          rw [hv1, hv2, hblk] at hm
          simp only [LoopMem, Cells, IdCells]
          rw [← h14, ← h12, iws_mem_ty hLay hkl hT.1, ← hbx]
          xsep hm
        · lia

end ConLecheX86.Prove.F1.PaIndRes
