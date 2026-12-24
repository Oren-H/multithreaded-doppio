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

omit [XHost] in
theorem iws_blk_rc {x : Args} (L : Layout x) {k : Nat} (hk : k < x.rcs.length) :
    ((IWs x x.tys.length x.cts.length k).drop (x.or + 15 * k)).take 15 = (x.IW.drop (x.or + 15 * k)).take 15 := by
  refine sel_window_eq (fun j hj => ⟨fun h => ?_, fun h => ?_⟩)
  · have e : x.or + 15 * k + (j - (x.or + 15 * k)) = j := by unfold win at hj; lia
    have := (nmask_rc L hk (f := j - (x.or + 15 * k)) (by unfold win at hj; lia) (Nat.le_refl _)
      (Nat.le_refl _)).1 (by rw [e]; exact h)
    lia
  · have e : x.or + 15 * k + (j - (x.or + 15 * k)) = j := by unfold win at hj; lia
    have := (emask_rc L hk (f := j - (x.or + 15 * k)) (by unfold win at hj; lia) (Nat.le_refl _)
      (Nat.le_refl _)).1 (by rw [e]; exact h)
    lia

omit [XHost] in
theorem iws_mem_rc {x : Args} (L : Layout x) {k : Nat} (hk : k < x.rcs.length)
    (hq : x.or + 15 * k + 15 ≤ x.IW.length) :
    (x.ib ↦₆₄* IWs x x.tys.length x.cts.length (k + 1)) = ((x.ib + BitVec.ofNat 64 (8 * (x.or + 15 * k))) ↦₆₄*
      ((((x.IW.drop (x.or + 15 * k)).take 15).set 7 (rsN x (x.IW.getD (x.or + 15 * k + 7) 0#64))).set 14
        (rsE x (x.IW.getD (x.or + 15 * k + 14) 0#64)))) ∗
      holes x.ib (IWs x x.tys.length x.cts.length k) (x.or + 15 * k) 15 := by
  have hl : (IWs x x.tys.length x.cts.length k).length = x.IW.length := sel_length
  have hA : ((IWs x x.tys.length x.cts.length k).take (x.or + 15 * k)).length = x.or + 15 * k := by
    rw [List.length_take]; lia
  have hW : (((IWs x x.tys.length x.cts.length k).drop (x.or + 15 * k)).take 15).length = 15 := by
    rw [List.length_take, List.length_drop]; lia
  have e : IWs x x.tys.length x.cts.length (k + 1) = (IWs x x.tys.length x.cts.length k).take (x.or + 15 * k) ++
      ((((x.IW.drop (x.or + 15 * k)).take 15).set 7 (rsN x (x.IW.getD (x.or + 15 * k + 7) 0#64))).set 14
        (rsE x (x.IW.getD (x.or + 15 * k + 14) 0#64))) ++
      (IWs x x.tys.length x.cts.length k).drop (x.or + 15 * k + 15) := by
    rw [← iws_blk_rc L hk, win_set _ _ _ _ 14 _ hA (by rw [List.length_set]; lia),
      win_set _ _ _ _ 7 _ hA (by lia), win_whole, IWs, IWs, sel_set_M, sel_set_N (fun h => by
        rcases h with h | h
        · have := (nmask_rc L hk (f := 14) (by lia) (Nat.le_refl _) (Nat.le_refl _)).1 h; lia
        · lia)]
    exact sel_congr (fun j _ => nmask_succ_r _ _ k j) (fun j _ => emask_succ_r _ _ k j)
  have hW' : ((((x.IW.drop (x.or + 15 * k)).take 15).set 7 (rsN x (x.IW.getD (x.or + 15 * k + 7) 0#64))).set 14
      (rsE x (x.IW.getD (x.or + 15 * k + 14) 0#64))).length = 15 := by
    simp only [List.length_set, List.length_take, List.length_drop]; lia
  rw [e, win_join _ _ _ _ _ (by lia) hW']

omit [XHost] in
theorem free_rA {x : Args} (L : Layout x) {k : Nat} (hk : k < x.rcs.length) :
    ∀ j, win (LS.off x (.rA k)) (LS.len x (.rA k)) j → ¬ lmask x x.tys.length k j ∧ ¬ False := fun j hj =>
  ⟨fun h => by
    have := (lmask_at L (Nat.le_refl _) (Nat.le_of_lt hk) (s := .rA k) (show k < x.rcs.length from hk) hj).1 h
    exact Nat.lt_irrefl _ this, id⟩

omit [XHost] in
theorem lws_succ_r (x : Args) (k : Nat) :
    sel (rsN x) (rsE x) (fun j => lmask x x.tys.length k j ∨ win (LS.off x (.rA k)) (LS.len x (.rA k)) j)
      (fun _ => False) x.LW = LWs x x.tys.length (k + 1) :=
  sel_congr (fun j _ => (lmask_succ_r _ k j).symm) (fun _ _ => Iff.rfl)

omit [XHost] in
/-- The addresses of a loop cut's frame, relative to the `rsp` of the entry. -/
theorem frame_adr {a b : BitVec 64} (h : a = b - 24#64) :
    a + 24#64 = b ∧ a + 16#64 = b - 8#64 ∧ a + 8#64 = b - 16#64 ∧ a - 8#64 = b - 32#64 ∧ a + 32#64 = b + 8#64 := by
  subst h; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
/-- The three saved words and the call's return slot below the return cell are the reservation of 32 bytes. -/
theorem frame32 (r a b c : BitVec 64) :
    (memRegion (r - 32#64) 8 ∗ ((r - 24#64) ↦₆₄ a) ∗ ((r - 16#64) ↦₆₄ b) ∗ ((r - 8#64) ↦₆₄ c)) ⊢
      memRegion (r - 32#64) 32 := by
  have e0 : memRegion (r - 32#64) 32 = memRegion (r - 32#64) 8 ∗ memRegion (r - 32#64 + BitVec.ofNat 64 8) 24 :=
    memRegion_split (r - 32#64) 8 24 (by decide)
  have e1 : memRegion (r - 24#64) 24 = memRegion (r - 24#64) 8 ∗ memRegion (r - 24#64 + BitVec.ofNat 64 8) 16 :=
    memRegion_split (r - 24#64) 8 16 (by decide)
  have e2 : memRegion (r - 16#64) 16 = memRegion (r - 16#64) 8 ∗ memRegion (r - 16#64 + BitVec.ofNat 64 8) 8 :=
    memRegion_split (r - 16#64) 8 8 (by decide)
  rw [show r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at e0
  rw [show r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at e1
  rw [show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at e2
  rw [e0, e1, e2]
  exact SepProp.sepConj_mono_right (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _)))

/-- A return of `pa_ind_res`: what the contract's outcome asks, from the views and the memory. -/
theorem ires_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hres : ResOK x)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 32#64) 32 ∗
      (Cells x t.regs.r14.toBitVec t.regs.rdi.toBitVec (IWs x x.tys.length x.cts.length x.rcs.length)
        (LWs x x.tys.length x.rcs.length) (RWs x x.rcs.length 0) ∗ R)) :
    iresC.Outcome 32 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by decide)
  refine SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left ?_))) hm
  simp only [iresC, MachineData.noMem]
  exact SepProp.pure_intro hres

set_option maxHeartbeats 4000000 in
theorem r_rc {k0 : Nat} (hk : XInfixAt code k0) (hrl : rlW.Meets 0 (Kraken.Labels.label! "pa_rlist"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (k : Nat) :
    (cuts x R ra t).Region (iresC.Outcome 32 x R ra t) (.rc k) := by
  xenter hk
  obtain ⟨⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal⟩, hkR, hD, hbx, hbp⟩ := hpre
  have hargs0 := hargs
  obtain ⟨hLRl, hL2, hL3, hL4, hL5, hL6, hL7, hT, hC, hR, hU, hLay, hnm, hex, hcap, hiw, hlw, hrw⟩ := hargs0
  have hacc0 := hacc
  obtain ⟨hS, hNM, hEX, hLR, hIB, hLB, hRB⟩ := hacc0
  rw [← h14] at hS
  have hcl := hnm.len
  have hcle := hex.len
  simp only [LoopMem, Cells, IdCells]
  rw [← h14, ← h12]
  by_cases hkk : k = x.rcs.length
  · subst hkk
    have hbp0 : s.regs.rbp.toBitVec = 0#64 := by rw [hbp, Nat.sub_self]
    have hl8 : 8 * x.LW.length < 2 ^ 64 := by lia
    have hsr : RdOK (s.regs.rsp.toBitVec - 8#64) 40 := by
      rw [(frame_adr hsp).2.2.2.1]; exact hstk.1
    have F := fun (_ : Unit) => And.intro hsp <| And.intro h12 <| And.intro h13 <| And.intro h14 <| And.intro h15 <|
      And.intro hdf <| And.intro hkept <| And.intro hD <| And.intro hT <| And.intro hC <| And.intro hR <|
      And.intro hU <| And.intro hLay <| And.intro hnm <| And.intro hex <| And.intro hl8 hrw
    clear hsp h12 h13 h14 h15 hdf hkept hD hT hC hR hU hLay hnm hex hl8 hrw hargs hacc hstk hal hkR hbx hbp hLRl hL2
      hL3 hL4 hL5 hL6 hL7 hcap hiw hlw hNM hEX hLR hIB hLB hRB hcl hcle
    xstep 3
    rotate_left
    · exfalso; rename_i hb; simp [hbp0] at hb
    clear hbp0
    xrun hk
    xend
    obtain ⟨hsp, h12, h13, h14, h15, hdf, hkept, hD, hT, hC, hR, hU, hLay, hnm, hex, hl8, hrw⟩ := F ()
    obtain ⟨e1, e2, e3, e5, e6⟩ := frame_adr hsp
    refine ires_ret ?_ hdf ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept (res_views hLay hD hT hC hR hU hnm hex hl8 hrw) ?_
    · exact e6
    · simp only [Cells, IdCells]
      rw [← h14, ← h12]
      rw [e1, e2, e3, e5, hsp] at hm
      refine SepProp.Satisfies.mono (SepProp.entails_trans ?_ (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left (frame32 t.regs.rsp.toBitVec t.regs.r12.toBitVec t.regs.rbp.toBitVec
          t.regs.rbx.toBitVec)))) hm
      xent
  · have hkl : k < x.rcs.length := by lia
    have hbp0 : s.regs.rbp.toBitVec ≠ 0#64 := by
      rw [hbp]; intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hR.1; lia)] at this
      simp at this; lia
    have hlen := hR.1
    have hq : x.or + 15 * k + 15 ≤ (IWs x x.tys.length x.cts.length k).length := by
      rw [IWs, sel_length]; lia
    rw [win_split x.ib (IWs x x.tys.length x.cts.length k) (x.or + 15 * k) 15 hq, ← hbx, iws_blk_rc hLay hkl]
    obtain ⟨blk, hblk⟩ : ∃ b, b = (x.IW.drop (x.or + 15 * k)).take 15 := ⟨_, rfl⟩
    rw [← hblk]
    have hbl : blk.length = 15 := by
      rw [hblk, List.length_take, List.length_drop]; lia
    have hbR : WrOK s.regs.rbx.toBitVec 120 := by
      rw [hbx]; exact hIB.sub _ _ (by lia)
    have hb : ∀ f, f < 15 → blk.getD f 0#64 = x.iw (x.or + 15 * k + f) := fun f hf => by
      rw [hblk]; exact getD_win hf
    have hl8 : 8 * x.LW.length < 2 ^ 64 := by lia
    have hRk := hR.2 k hkl
    obtain ⟨hcA, offA, hpA, hlA, -⟩ := hRk.all
    have hpA' : x.iw (x.or + 15 * k + 1) = x.lb + BitVec.ofNat 64 (8 * offA) := hpA
    have hcA' : (x.iw (x.or + 15 * k + 2)).toNat = x.rcs[k].all.length := hcA
    have hoA : LS.off x (.rA k) = offA := by
      show x.offL (x.iw (x.or + 15 * k + 1)) = offA
      rw [hpA']; exact offL_eq hlA hl8
    have hnA : LS.len x (.rA k) = x.rcs[k].all.length := hcA'
    obtain ⟨hcU, offU, hpU, hlU, -⟩ := hU k hkl
    have hpU' : x.iw (x.or + 15 * k + 12) = x.rb + BitVec.ofNat 64 (8 * offU) := hpU
    have hoU : rbase x k = offU := by
      show x.offR (x.iw (x.or + 15 * k + 12)) = offU
      rw [hpU']; exact offR_eq hlU hrw
    have hwA : LS.off x (.rA k) + LS.len x (.rA k) ≤ x.LW.length := by rw [hoA, hnA]; exact hlA
    have F := fun (_ : Unit) => And.intro hsp <| And.intro h12 <| And.intro h13 <| And.intro h14 <| And.intro h15 <|
      And.intro hdf <| And.intro hkept <| And.intro hargs <| And.intro hacc <| And.intro hstk <| And.intro hal <|
      And.intro hD <| And.intro hbx <| And.intro hbp <| And.intro hlen <| And.intro hLay <| And.intro hnm <|
      And.intro hcap <| And.intro hlw <| And.intro hLB <| And.intro hblk <| And.intro hb <| And.intro hwA <|
      And.intro hpA' <| And.intro hcA' <| And.intro hoA <| And.intro hnA <| And.intro hpU' hoU
    have G := And.intro hbl <| And.intro hcl <| And.intro hcle hcap
    clear hsp h12 h13 h14 h15 hdf hkept hargs hacc hstk hal hD hbx hbp hlen hLay hnm hcap hlw hLB hblk hb hwA hpA'
      hcA' hoA hnA hpU' hoU hkR hLRl hL2 hL3 hL4 hL5 hL6 hL7 hT hC hR hU hex hiw hrw hLR hIB hRB hcl hcle
      hbl hq hl8 hRk hcA hpA hlA hcU hpU hlU hkk
    xrun hk
    · obtain ⟨-, -, -, h14, h15, hdf, hkept, -⟩ := F ()
      xend; simp only [← SepProp.sepConj_assoc] at hm
      exact Or.inr ⟨⟨GiveUp.decline, h14, h15, hdf, hkept⟩, end_left hm⟩
    have hsh : (blk.getD 11 0#64 ||| blk.getD 10 0#64 ||| blk.getD 9 0#64 ||| blk.getD 8 0#64) >>> 32 = 0#64 := by
      assumption
    obtain ⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal, hD, hbx, hbp, hlen, hLay, hnm, hcap, hlw,
      hLB, hblk, hb, hwA, hpA', hcA', hoA, hnA, hpU', hoU⟩ := F ()
    xcallHe hrl with (⟨x.m, x.lb, LWs x x.tys.length k, LS.off x (.rA k), LS.len x (.rA k), x.p.names⟩ : WArgs)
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
      · show blk.getD 1 0#64 = x.lb + BitVec.ofNat 64 (8 * LS.off x (.rA k))
        rw [hb 1 (by lia), hoA, hpA']
      · show (blk.getD 2 0#64).toNat = LS.len x (.rA k)
        rw [hb 2 (by lia), hnA, hcA']
      · rw [LWs, sel_length]; exact hwA
      · show LS.len x (.rA k) < 2 ^ 32
        lia
    case hacc =>
      refine ⟨hS, hNM, ?_⟩
      show WrOK (x.lb + BitVec.ofNat 64 (8 * LS.off x (.rA k))) (8 * LS.len x (.rA k))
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
      have hA := win_bound (free_rA hLay hkl) hφ
      simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64, BitVec.sub_zero,
        memRegion_zero, SepProp.emp_sepConj, IdCells]
      rw [LWs, out_sel hwA (free_rA hLay hkl), lws_succ_r]
      have FA := fun (_ : Unit) => hA
      clear hA hφ hsp h12 h13 h14 h15 hdf hkept hargs hacc hstk hal hD hbx hbp hlen hLay hnm hcap hlw hLB hblk hb
        hwA hpA' hcA' hoA hnA hpU' hoU
      xrun hk
      · obtain ⟨-, -, -, h14, h15, hdf, hkept, -⟩ := F ()
        xend; simp only [← SepProp.sepConj_assoc] at hm
        exact Or.inr ⟨⟨by first | exact ConLecheX86.Prove.Exit.GiveUp.reject | exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, rfl, hkept⟩, end_left hm⟩
      have hn1 : (blk.getD 7 0#64).toNat < x.m.cap := by
        have h : (blk.getD 7 0#64).ult (BitVec.ofNat 64 x.m.cap) = true := by assumption
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h; lia
      have hi4 : ((blk.getD 7 0#64) * 4#64).toNat = 4 * (blk.getD 7 0#64).toNat := PaLps.mul4_toNat (by lia)
      have G1 := And.intro hn1 hi4
      clear hn1 hi4
      xrun hk
      · obtain ⟨-, -, -, h14, h15, hdf, hkept, -⟩ := F ()
        xend; simp only [← SepProp.sepConj_assoc] at hm
        exact Or.inr ⟨⟨GiveUp.reject, h14, h15, by first | exact hdf | rfl, hkept⟩, end_left hm⟩
      all_goals have hz4 := bnd_of G1.2 G1.1 (by assumption)
      · obtain ⟨-, -, -, h14, h15, hdf, hkept, -⟩ := F ()
        xend; simp only [← SepProp.sepConj_assoc] at hm
        exact Or.inr ⟨⟨by first | exact ConLecheX86.Prove.Exit.GiveUp.reject | exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, rfl, hkept⟩, end_left hm⟩
      have hs14 : ∀ v, (blk.set 7 v).getD 14 0#64 = blk.getD 14 0#64 := fun v => by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_set]; simp
      rw [hs14]
      have hn2 : (blk.getD 14 0#64).toNat < x.m.cap := by
        have h : ((blk.set 7 (BitVec.setWidth 64 (x.m.nm.cells.getD (BitVec.toNat (blk.getD 7 0#64 * 4#64) / 4)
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
      xcut (.ru k 0)
      · obtain ⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal, hD, hbx, hbp, hlen, hLay, hnm, hcap,
          hlw, hLB, hblk, hb, hwA, hpA', hcA', hoA, hnA, hpU', hoU⟩ := F ()
        obtain ⟨h1110_9, h8'⟩ := shr32_or hsh
        obtain ⟨h1110, h9'⟩ := shr32_or h1110_9
        obtain ⟨h11', h10'⟩ := shr32_or h1110
        have hg : ∀ (L : List (BitVec 64)) (i j : Nat) (v : BitVec 64), i ≠ j →
            (L.set i v).getD j 0#64 = L.getD j 0#64 := fun L i j v h => by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]
        have hrc64 : rcnt x k < 2 ^ 64 := (x.iw (x.or + 15 * k + 13)).isLt
        refine ⟨⟨hsp, h12, h13, h14, h15, rfl, hkept, hargs, hacc, hstk, hal⟩, hkl, Nat.zero_le _,
          Done.srh hD hA ?_ ?_ ?_, hbx, hbp, ?_, ?_, rfl, rfl, rfl, rfl⟩
        · rw [← hb 7 (by lia)]; exact hz4
        · rw [← hb 14 (by lia)]; exact hz5
        · rw [← hb 11 (by lia), ← hb 10 (by lia), ← hb 9 (by lia), ← hb 8 (by lia)]
          exact ⟨shr32_lt h11', shr32_lt h10', shr32_lt h9', shr32_lt h8'⟩
        · rw [hg _ 14 12 _ (by decide), hg _ 7 12 _ (by decide), hb 12 (by lia), hpU', hoU]
        · rw [hg _ 14 13 _ (by decide), hg _ 7 13 _ (by decide), hb 13 (by lia)]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, Nat.sub_zero, Nat.mod_eq_of_lt hrc64]
          rfl
      · obtain ⟨-, h12, -, h14, -, -, -, -, -, -, -, -, hbx, -, hlen, hLay, -, -, -, -, hblk, hb, -⟩ := F ()
        have hv1 : BitVec.setWidth 64 (x.m.nm.cells.getD (BitVec.toNat (blk.getD 7 0#64 * 4#64) / 4) 0#32) =
            rsN x (x.IW.getD (x.or + 15 * k + 7) 0#64) := by
          rw [hi4, show 4 * (blk.getD 7 0#64).toNat / 4 = (blk.getD 7 0#64).toNat by lia, hb 7 (by lia)]
          rfl
        have hv2 : BitVec.setWidth 64 (x.m.ex.cells.getD (BitVec.toNat (blk.getD 14 0#64 * 4#64) / 4) 0#32) =
            rsE x (x.IW.getD (x.or + 15 * k + 14) 0#64) := by
          rw [hi5, show 4 * (blk.getD 14 0#64).toNat / 4 = (blk.getD 14 0#64).toNat by lia, hb 14 (by lia)]
          rfl
        rw [hv1, hv2, hblk] at hm
        simp only [LoopMem, Cells, IdCells]
        rw [← h14, ← h12, iws_mem_rc hLay hkl (by lia), ← hbx]
        xsep hm
      · lia

end ConLecheX86.Prove.F1.PaIndRes
