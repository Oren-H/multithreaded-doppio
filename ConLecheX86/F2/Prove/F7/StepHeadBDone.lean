import ConLecheX86.F2.Prove.F7.StepHeadBFacts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Step
open_if_ns ConLecheX86.Prove

open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm
open ConLecheX86.F2.Prove.F7.Loop (UnfoldM stepUC uwlC HDL limW resUW costUW wpS_callKJ)

noncomputable section

section Regions

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) (UW : UnfoldM)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 16000000 in
theorem r_hbDone (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW nu n)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (sl : List (BitVec 64)) (ua : Bool) (hintA : ReducibilityHint) (hA φc cur : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n y R ra t).Region
      ((stepUC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n).Outcome 0 y R ra t) (.hbDone sl ua hintA hA φc cur) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hax, hhd, hlc, hHA, hSA, hφ, hrep, hacc⟩ := hpre
  have hsl : cStackSlack = 331776 := rfl
  have ht104 : 104 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  simp only [CutMem, FrameS, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s] at hmem ⊢
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard (by omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
  have hwf := hrep.1.wf
  have hwf2 := hrep.1.wf2
  obtain ⟨vc, hvc⟩ := Option.isSome_iff_exists.mp hlc
  obtain ⟨-, -, -, hcend, hc32⟩ := live_facts2 hrep.1 hvc
  have hspc := span_of_viewE hrep.1 hvc
  obtain ⟨⟨hwS, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hrB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact hwB
  have hWr : WrOK s.regs.r14.toBitVec 4096 := by rw [h14, hS]; exact hwS
  have htc := ConLecheX86.F2.Prove.F7.QuickDefeq.tag32 hrep.1.arena hvc
  have hax' : s.regs.rax.toBitVec = BitVec.ofNat 64 cur := hb_bv hax
  have hcl : cur < y.x.img.us.length := by omega
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, rfl⟩ := list8 hlen
  have hSA' := slotsF_keep (sl' := (([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).set 5 0#64)) rfl rfl rfl rfl hSA
  bv_hiddenK (xstep 5)
  all_goals bv_pruneK
  ·
    have h4 := ‹(BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) == 4#8) = false›
    rw [hax] at h4
    have hnc : tagOf (.e vc) ≠ 4 := tag8_ne hrep.1.arena hvc h4
    have hHB := head_nonconst (fe := y.fe) hhd hvc (hb_nonconst_of_tag hnc)
    xcut (.disp (([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).set 5 0#64) ua hintA hA false .opaque cur φc)
    · exact ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, rfl, hbx, hbp,
        hHA, hSA', ⟨hhd, hlc, hHB.1, hHB.2, by decide⟩, slots_false hax' rfl, hφ, hrep, hacc⟩
    · simp only [CutMem, FrameS, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    · omega
  ·
    have h4 := ‹BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) = 4#8›
    rw [hax] at h4
    replace h4 := tag8_eq hrep.1.arena hvc (by decide : 4 < 32) h4
    obtain ⟨nm, us, rfl⟩ := hb_const_of_tag h4
    obtain ⟨⟨vn, hvn⟩, ⟨L, hL⟩, hnm32, hus32, hpk⟩ := hb_viewE_const2 hrep.1 hvc
    obtain ⟨hnmu, husu⟩ := hb_pack_units hpk hnm32 hus32
    have husu' : y.x.img.us.getD (cur + 3) 0#32 = BitVec.ofNat 32 us := husu
    obtain ⟨hLw, hLsp, hL4⟩ := hb_viewLs_len2 hrep.1 hL
    have hc8 : cur + 8 ≤ y.x.img.us.length := by rw [hb_units_const] at hcend; exact hcend
    have harea' : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 112) (by omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at this
    have her : ConLecheX86.F2.Prove.Env.EnvRep y.σ.store y.fe y.x.img y.x.env := hrep.2.2.1.1
    have hrdi : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat = nm := by
      rw [hax, hnmu, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have hnw := ConLecheX86.F2.Prove.Env.name_word_lt_nat hrep.1 hvn
    have hdi4 : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat + 4 <
        y.x.img.us.length := by rw [hrdi]; omega
    have h14s : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
    have hSt : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hWr
    have hrdEb : RdOK (s.regs.r14.toBitVec + 1248#64) 8 := by
      refine RdOK.within hSt ?_
      rw [X86WP.bv_add_sub_cancel_left]
      simp only [BitVec.toNat_ofNat]; omega
    rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
    simp only [Env.EnvCells]
    rw [← h14s]
    have hslot := hax'
    have hfl := hpk
    have hφc := hφ
    have h2F := @id (((([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).set 5 0#64)).getD 5 0#64 = 0#64) rfl
    have hlsw := ha_viewLs_len2 hrep.1 hL
    have hlw4 := ha_viewLs_len_lt2 hrep.1 hL
    have hus3 : us + 3 < y.x.img.us.length := by have := hlsw.2.1; have := hlsw.2.2; omega
    have hLs : y.σ.store.lsLen? us = some L.length := by simp [Store.lsLen?, hL]
    obtain ⟨hlw, hlw2, hlw3⟩ := hlsw
    bv_hiddenK (xstep 5)
    all_goals bv_pruneK
    ·
      xcut (.efB (([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).set 5 0#64) ua hintA hA φc cur nm us default)
      · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, rfl, hbx, hbp, hrdi, hslot, h2F, hhd, hlc, hvc, hHA, hSA', hφ, hrep, hacc⟩
      · simp only [CutMem, FrameS, KCells, StoreCells2]
        rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
        simp only [Env.EnvCells]
        rw [← h14s]
        xsep hm
      all_goals omega
    ·
      rename_i hnz
      rw [hrdi] at hnz
      obtain ⟨c, hfv, hok⟩ := ConLecheX86.Hand.Prove.Env.FindInline.found her hvn rfl hnz
      have hrw : (BitVec.setWidth 64 (y.x.img.us.getD
          ((BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat + 4) 0#32)).toNat =
          (y.x.img.us.getD (nm + 4) 0#32).toNat := by
        rw [hrdi, BitVec.toNat_setWidth]; have := (y.x.img.us.getD (nm + 4) 0#32).isLt; omega
      generalize BitVec.setWidth 64 (y.x.img.us.getD
          ((BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat + 4) 0#32) = rW at hrw ⊢
      have ho32 := (y.x.img.us.getD (nm + 4) 0#32).isLt
      generalize (y.x.img.us.getD (nm + 4) 0#32).toNat = o at hok hrw ho32
      have hwE : RdOK y.x.env.eb (8 * y.x.env.ews.length) := RdOK.of_wr hacc.2.2.1.1
      have hle : o + 6 ≤ y.x.env.ews.length := Nat.le_trans hok.1 her.et_le
      bv_hiddenK (xstep 6)
      ·
        rename_i hk2
        rw [idx8 hrw ho32, byte8] at hk2
        have hk2' : fld (y.x.env.ews.getD o 0#64) 0 8 ≠ 2 := fun h => by rw [h] at hk2; exact absurd hk2 (by decide)
        have hnd := ha_kind_ndefn hok.2.2.2.2 hk2'
        obtain ⟨hu, hh⟩ := head_nodefn (fe := y.fe) (σ := y.σ) hhd hvc
          (by intro cv val h hh; rw [hfv] at hh; exact hnd cv val h (Option.some.inj hh))
        xcut (.disp (([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).set 5 0#64) ua hintA hA false .opaque cur φc)
        · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, rfl, hbx, hbp, hHA, hSA', ⟨hhd, hlc, hu, hh, by decide⟩, slots_false hslot h2F, hφ, hrep, hacc⟩
        · simp only [CutMem, FrameS, KCells, StoreCells2]
          rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
          simp only [Env.EnvCells]
          rw [← h14s]
          xsep hm
        all_goals omega
      ·
        rename_i hk2
        rw [idx8 hrw ho32, byte8] at hk2
        have hk2' : fld (y.x.env.ews.getD o 0#64) 0 8 = 2 := (ha_ofNat8_inj (ha_fld_lt _ 0 8) (by decide)).mp hk2
        obtain ⟨cv, val, hint, p, rfl, hD⟩ := rec_defn hok her.et_le hk2'
        have hu' := (head_defn (fe := y.fe) (σ := y.σ) hhd hvc hfv hLs).1
        have hh := (head_defn (fe := y.fe) (σ := y.σ) hhd hvc hfv hLs).2
        try rw [idx8 hrw ho32]
        generalize hL3 : ((([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).set 5 0#64).set 6 (X86WP.Heap.putW ((([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).set 5 0#64).getD 6 0#64) 0 .W32
            (BitVec.setWidth 32 (BitVec.setWidth 16 (y.x.env.ews.getD o 0#64))))).set 7 rW = sl3
        obtain ⟨hl3, hg3, hg4, hgk⟩ := two_sets (l := (([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).set 5 0#64)) (i := 6) (j := 7)
          (a := X86WP.Heap.putW ((([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).set 5 0#64).getD 6 0#64) 0 .W32 (BitVec.setWidth 32 (BitVec.setWidth 16 (y.x.env.ews.getD o 0#64)))) (b := rW)
          rfl (by decide) (by decide) (by decide)
        rw [hL3] at hl3 hg3 hg4 hgk
        have hS0 : sl3.getD 1 0#64 = BitVec.ofNat 64 cur := (hgk 1 (by decide) (by decide)).trans hslot
        have hS3 : BitVec.setWidth 32 (sl3.getD (3 + 3 * 1) 0#64) = BitVec.ofNat 32 (2 + 256 * hcode hint) := by
          rw [show 3 + 3 * 1 = 6 from rfl, hg3]; exact (put32 _ _).trans (kh32 hk2' hD.code)
        have hS4 : hcode hint = 2 → PlaceAt (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x.env (sl3.getD (4 + 3 * 1) 0#64) (hht hint) := by
          intro hc2
          rw [show 4 + 3 * 1 = 7 from rfl, hg4]
          exact ⟨y.x.env, HEq.rfl, place_of_env rfl hle (hD.height hc2) (show rW = BitVec.ofNat 64 o by rw [← hrw, BitVec.ofNat_toNat, BitVec.setWidth_eq])⟩
        have h2F3 : sl3.getD 5 0#64 = 0#64 := (hgk 5 (by decide) (by decide)).trans h2F
        have hSA3 := slotsF_keep (hgk 0 (by decide) (by decide)) (hgk 2 (by decide) (by decide)) (hgk 3 (by decide) (by decide)) (hgk 4 (by decide) (by decide)) hSA'
        clear hL3
        have hp32 := hD.list_lt
        have hp64 : (BitVec.ofNat 64 p).toNat = p := by simp only [BitVec.toNat_ofNat]; omega
        have hpl := hD.list_in
        have hlps32 := hD.count_lt
        refine ha_wpS_rcx (v := BitVec.ofNat 64 p) ?_ ?_
        · exact (ha_hi32_read (j := o + 1) (by rw [hrw]) rfl).trans (congrArg (BitVec.ofNat 64) hD.list)
        xstep 1
        refine ha_wpS_rcx (v := BitVec.ofNat 64 cv.lps.length) ?_ ?_
        · exact (ha_lo32_read (j := p) (by first | omega |
            (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega))).trans (by rw [hD.count])
        refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
          (hb_unit_read (a := s.regs.r15.toBitVec) (idx := s.regs.rax.toBitVec) (by xent) (by rw [hax]; omega))
          (hb_unit_acc hax hrB (by omega) (by omega)))) WrM.reg32 ?_
        refine ha_wpS_rsi (v := BitVec.ofNat 64 us) ?_ ?_
        · exact ha_unit_hi hax hfl hnm32 hus32
        have hus64 : (BitVec.ofNat 64 us).toNat = us := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hus32 (by decide))
        refine wpS_cmp RdM.reg64 (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
          (hb_count_read (a := s.regs.r15.toBitVec) (idx := BitVec.ofNat 64 us) hus64 (by xent) hus3)
          (hb_count_acc hus64 hrB hus3 hus32))) ?_
        xrunH hk
        ·
          rename_i hcmp
          have hne : cv.lps.length ≠ L.length := by
            first
            | exact ha_cmp_ne (by first | (simp only [hus64]) | omega | (rw [hus64]) |
                (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
            | exact ha_cmp_ne' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
                (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
          have hu : unfoldableHeadH y.fe y.a.b y.σ = .ok (false, y.σ) := by
            rw [hu', show (L.length == cv.lps.length) = false from beq_eq_false_iff_ne.mpr (Ne.symm hne)]
          xcut (.disp sl3 ua hintA hA false hint cur φc)
          · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hl3, hbx, hbp, hHA, hSA3, ⟨hhd, hlc, hu, hh, hD.bound⟩, slots_false hS0 h2F3, hφ, hrep, hacc⟩
          · simp only [CutMem, FrameS, KCells, StoreCells2]
            rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
            simp only [Env.EnvCells]
            rw [← h14s]
            xsep hm
          all_goals omega
        ·
          rename_i hcmp
          have heq : cv.lps.length = L.length := by
            first
            | exact ha_cmp_eq (by first | (simp only [hus64]) | omega | (rw [hus64]) |
                (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
            | exact ha_cmp_eq' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
                (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
          have hu : unfoldableHeadH y.fe y.a.b y.σ = .ok (true, y.σ) := by
            rw [hu', heq, beq_self_eq_true]
          xcut (.disp (sl3.set 5 1#64) ua hintA hA true hint cur φc)
          · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, (by first | exact hl3 | exact (List.length_set ..).trans hl3), hbx, hbp, hHA, flag_keep hl3 hSA3, ⟨hhd, hlc, hu, hh, hD.bound⟩, (flag_set hl3 (by decide) hS0 hS3 hS4).2, hφ, hrep, hacc⟩
          · simp only [CutMem, FrameS, KCells, StoreCells2]
            rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
            simp only [Env.EnvCells]
            rw [← h14s]
            xsep hm
          all_goals omega

end Regions

end

end ConLecheX86.F2.Prove.F7.Step
