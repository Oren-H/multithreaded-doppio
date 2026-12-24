import ConLecheX86.F2.Prove.Store.WordRd
import ConLecheX86.F2.Prove.F7.Lazy
import ConLecheX86.Hand.Prove.F7.LazyInCode
import ConLecheX86.F2.Prove.F7.StepHead2Base
import ConLecheX86.F2.Prove.F7.StepHeadBWalk
import ConLecheX86.F2.Prove.F7.StepHeadBDone
import ConLecheX86.F2.Prove.F7.StepHeadBFind
import ConLecheX86.F2.Prove.F7.StepUnf2
import ConLecheX86.F2.Prove.F7.StepDisp2
import ConLecheX86.Hand.Prove.F7.LazyRec

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Lazy
open_if_ns ConLecheX86.Prove
open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm
open ConLecheX86.F2.Prove.F7.Loop
open ConLecheX86.F2.Prove.F7.Step hiding contS b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b16c b16n b17 b18 b19 b20 code Callees Cut cuts CutMem FrameS r_hbS r_hb r_hbDone r_disp r_unfA r_unfB r_same r_quick r_out

section RegionsW

variable [XHost] (K : EnvV → Nat → Bool → KnotH) (UW : ConLecheX86.F2.Prove.F7.Loop.UnfoldM)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 16000000 in
/-- **The look-up out of line**: `env_find`'s answer; no constant: on without it; else its record, of ENV or of the overlay. -/
theorem s_efB_f (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW nu n) (xL : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (g : G (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (w u : BitVec 64) (sl : List (BitVec 64)) (hintA : ReducibilityHint) (hA φc cur nm us : Nat) (c0 : CInfoH) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n xL R ra t).Region ((lazyLC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n).Outcome 0 xL R ra t)
      (.s y g w u (.efB sl false hintA hA φc cur nm us c0)) := by
  xenter hk
  obtain ⟨hctx, h13, ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, hrdi, hslot, hhd, hlc, hvc, hHA, hSA', hφc, hrep, hacc⟩⟩ := hpre
  have hsl : cStackSlack = 331776 := rfl
  have ht104 : 104 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  have h14s : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have hwf := hrep.1.wf
  have hspc := span_of_viewE hrep.1 hvc
  have hcur1 : 1 ≤ cur := hspc.1
  have hcur32 : cur < 2 ^ 32 := hspc.2.2.2
  have hcur64 : (BitVec.ofNat 64 cur).toNat = cur := by rw [BitVec.toNat_ofNat]; omega
  obtain ⟨⟨hwS0, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hwB' : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact hwB
  obtain ⟨-, -, hnm32, hus32, hfl⟩ := ha_viewE_const2 hrep.1 hvc
  have hc8 : cur + 8 ≤ y.x.img.us.length := by
    have hcend := (ConLecheX86.Prove.Store.live_facts2 hrep.1 hvc).2.2.2.1
    have hu8 : (Node.e (NodeE.const nm us)).units = 8 := by simp [Node.units, Node.small, Node.words]
    rw [hu8] at hcend; exact hcend
  obtain ⟨hnmlt, ⟨nv, hvn⟩, ⟨L, hL⟩⟩ := ha_const_parts hwf hvc
  have her : ConLecheX86.F2.Prove.Env.EnvRep y.σ.store y.fe y.x.img y.x.env := hrep.2.2.1.1
  have hwE : WrOK y.x.env.eb (8 * y.x.env.ews.length) := hacc.2.2.1.1
  have hwR : WrOK y.x.env.rb (8 * y.x.env.rws.length) := hacc.2.2.1.2.2.2
  have hlsw := ha_viewLs_len2 hrep.1 hL
  have hlw4 := ha_viewLs_len_lt2 hrep.1 hL
  have hus3 : us + 3 < y.x.img.us.length := by have := hlsw.2.1; have := hlsw.2.2; omega
  have hLs : y.σ.store.lsLen? us = some L.length := by simp [Store.lsLen?, hL]
  obtain ⟨hlw, hlw2, hlw3⟩ := hlsw
  have harea' : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 112) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at this
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, rfl⟩ := list8 hlen
  simp only [CutMemL, FrameL, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s] at hmem ⊢
  rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl] at hmem ⊢
  simp only [Env.EnvCells] at hmem ⊢
  rw [← h14s] at hmem ⊢
  have hSt : RdOK s.regs.r14.toBitVec 4096 := by rw [h14s]; exact RdOK.of_wr hwS0
  have hrdEb : RdOK (s.regs.r14.toBitVec + 1248#64) 8 := by
    refine RdOK.within hSt ?_
    rw [X86WP.bv_add_sub_cancel_left]
    simp only [BitVec.toNat_ofNat]; omega
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard (by omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
  xrunH hk
  refine F2.Prove.F7.wpS_callEnvFind W (F := ?F2) (by xtgt) hc.stepc.find y y.x y.σ φc emp nm ?hmem ?h14
    ?h15 ?hrdi ⟨nv, hvn⟩ hrep ?hφ hacc ?harea ?hlo8 ?hal ?hdf ?hret ?hend
  case hmem =>
    simp only [KAt, KCells, StoreCells2]
    rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env = Env.EnvCells y.S y.x.env from rfl]
    simp only [Env.EnvCells]
    rw [← h15s, ← h14s]; xent
  case h14 => exact h14s
  case h15 => exact h15s
  case hrdi => exact hrdi
  case hφ => have : fuelTop = 4611686018427387904 := rfl; omega
  case harea => exact harea'
  case hlo8 => show y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (lazyLC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW hg' h14 h15 hkept
      (by first | exact any_absorb hm' | exact any_absorb (any_absorb hm') |
        exact any_absorb (any_absorb (any_absorb hm')))))
  case hret =>
    intro s2 φ' hφ' hfa hrdi2 h9 h10 h11
    simp only [KAt, KCells, StoreCells2]
    rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env = Env.EnvCells y.S y.x.env from rfl, ← h15s]
    simp only [Env.EnvCells]
    rw [← h14s]
    cases hfv : y.fe.findV y.σ.store nm with
    | none =>
      simp only [FindAns, hfv] at hfa
      obtain ⟨hr0, hd0⟩ := hfa
      obtain ⟨hu, hh⟩ := head_nodefn (fe := y.fe) (σ := y.σ) hhd hvc
        (by intro cv val h hh; rw [hfv] at hh; cases hh)
      rw [ha_regs_eq hr0 hd0]
      xrunH hk
      xcut (.s y g w u (.disp [v0, v1, v2, v3, v4, v5, v6, v7] false hintA hA false .opaque cur φ'))
      · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, hHA, hSA', ⟨hhd, hlc, hu, hh, by decide⟩, slotsL_false _ hslot, (Nat.le_trans hφ' hφc), hrep, hacc⟩⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]
        rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
        simp only [Env.EnvCells]
        rw [← h14s]
        xsep hm
      all_goals (first | omega | (simp only [sMeas]; omega))
    | some c =>
      simp only [FindAns, hfv] at hfa
      have hne0 := ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero her hfa
      obtain ⟨o, ⟨hra, hrd, hok⟩ | ⟨hra, hrd, hok⟩⟩ := hfa
      ·
        have ho6 := hok.1
        have hle : o + 6 ≤ y.x.env.ews.length := Nat.le_trans ho6 her.et_le
        have hgeo := her.eb_geom
        have ho32 : o < 2 ^ 32 := by have := her.ews_cap; omega
        have h8o : (BitVec.ofNat 64 (8 * o)).toNat = 8 * o := by simp only [BitVec.toNat_ofNat]; omega
        have h8 : (BitVec.ofNat 64 (8 * o)).toNat / 8 = o := by rw [h8o]; omega
        rw [ha_regs_eq hra hrd]
        rw [hra] at hne0
        have hoW : (y.x.env.eb + BitVec.ofNat 64 (8 * o) - y.x.env.eb).toNat = 8 * o := by
          rw [X86WP.bv_add_sub_cancel_left, h8o]
        have aW : RdOK (y.x.env.eb + BitVec.ofNat 64 (8 * o)) 2 := (RdOK.of_wr hwE).within (by rw [hoW]; omega)
        xnorm
        refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_lo (w := .W16) (a := y.x.env.eb) (ws := y.x.env.ews) (i := o) (by xent) hoW (by omega)) (fun rdW => ?_)
        bv_hiddenK (xstep 10)
        rotate_right 1
        have hoH : (y.x.env.eb + BitVec.ofNat 64 (8 * o) + 12#64 - y.x.env.eb).toNat = 8 * (o + 1) + 4 := by
          rw [BitVec.add_assoc, X86WP.bv_add_sub_cancel_left, BitVec.toNat_add, h8o]; simp only [BitVec.toNat_ofNat]; omega
        have aH : RdOK (y.x.env.eb + BitVec.ofNat 64 (8 * o) + 12#64) 4 := (RdOK.of_wr hwE).within (by rw [hoH]; omega)
        refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_hi (a := y.x.env.eb) (ws := y.x.env.ews) (i := o + 1) (by xent) hoH (by omega)) (fun rdH => ?_)
        bv_hiddenK (xstep 1)
        rotate_left 1
        all_goals try (rename_i h0; exact absurd h0 hne0)
        ·
          rename_i hk2
          rw [byte8] at hk2
          have hk2' : fld (y.x.env.ews.getD o 0#64) 0 8 ≠ 2 := fun h => by rw [h] at hk2; exact absurd hk2 (by decide)
          have hnd := ha_kind_ndefn hok.2.2.2.2 hk2'
          obtain ⟨hu, hh⟩ := head_nodefn (fe := y.fe) (σ := y.σ) hhd hvc
            (by intro cv val h hh; rw [hfv] at hh; exact hnd cv val h (Option.some.inj hh))
          xcut (.s y g w u (.disp [v0, v1, v2, v3, v4, v5, v6, v7] false hintA hA false .opaque cur φ'))
          · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, hHA, hSA', ⟨hhd, hlc, hu, hh, by decide⟩, slotsL_false _ hslot, (Nat.le_trans hφ' hφc), hrep, hacc⟩⟩
          · simp only [CutMemL, FrameL, KCells, StoreCells2]
            rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
            simp only [Env.EnvCells]
            rw [← h14s]
            xsep hm
          all_goals (first | omega | (simp only [sMeas]; omega))
        ·
          have hk2 : BitVec.setWidth 8 (y.x.env.ews.getD o 0#64) = 2#8 := by assumption
          rw [byte8] at hk2
          have hk2' : fld (y.x.env.ews.getD o 0#64) 0 8 = 2 := (ha_ofNat8_inj (ha_fld_lt _ 0 8) (by decide)).mp hk2
          obtain ⟨cv, val, hint, p, rfl, hD⟩ := rec_defn hok her.et_le hk2'
          have hu' := (head_defn (fe := y.fe) (σ := y.σ) hhd hvc hfv hLs).1
          have hh := (head_defn (fe := y.fe) (σ := y.σ) hhd hvc hfv hLs).2
          try rw [h8]
          generalize hL3 : ([v0, v1, v2, v3, v4, v5, v6, v7].set 6 (X86WP.Heap.putW ([v0, v1, v2, v3, v4, v5, v6, v7].getD 6 0#64) 0 .W32
              (BitVec.setWidth 32 (BitVec.setWidth 16 (y.x.env.ews.getD o 0#64))))).set 7 ((BitVec.ofNat 64 (8 * o)).sshiftRight 3) = sl3
          obtain ⟨hl3, hg3, hg4, hgk⟩ := two_sets (l := [v0, v1, v2, v3, v4, v5, v6, v7]) (i := 6) (j := 7)
            (a := X86WP.Heap.putW ([v0, v1, v2, v3, v4, v5, v6, v7].getD 6 0#64) 0 .W32 (BitVec.setWidth 32 (BitVec.setWidth 16 (y.x.env.ews.getD o 0#64)))) (b := ((BitVec.ofNat 64 (8 * o)).sshiftRight 3))
            rfl (by decide) (by decide) (by decide)
          rw [hL3] at hl3 hg3 hg4 hgk
          have hS0 : sl3.getD 1 0#64 = BitVec.ofNat 64 cur := (hgk 1 (by decide) (by decide)).trans hslot
          have hS3 : BitVec.setWidth 32 (sl3.getD (3 + 3 * 1) 0#64) = BitVec.ofNat 32 (2 + 256 * hcode hint) := by
            rw [show 3 + 3 * 1 = 6 from rfl, hg3]; exact (put32 _ _).trans (kh32 hk2' hD.code)
          have hS4 : hcode hint = 2 → PlaceAt (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x.env (sl3.getD (4 + 3 * 1) 0#64) (hht hint) := by
            intro hc2
            rw [show 4 + 3 * 1 = 7 from rfl, hg4]
            exact ⟨y.x.env, HEq.rfl, place_of_env_sar ho32 hle (hD.height hc2)⟩
          have hS5 : ValOf (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe y.σ y.x.env (sl3.getD (4 + 3 * 1) 0#64) hint cur := by
            refine ⟨_, _, _, _, hvc, hfv, ?_⟩
            rw [show 4 + 3 * 1 = 7 from rfl, hg4]
            exact ⟨y.x.env, HEq.rfl, rec_of_env_sar ho32 hle (defn_val hok)⟩
          have hSA3 := slots_keep (hgk 0 (by decide) (by decide)) (hgk 3 (by decide) (by decide)) (hgk 4 (by decide) (by decide)) hSA'
          clear hL3
          have hp32 := hD.list_lt
          have hp64 : (BitVec.ofNat 64 p).toNat = p := by simp only [BitVec.toNat_ofNat]; omega
          have hpl := hD.list_in
          have hlps32 := hD.count_lt
          refine ha_wpS_rcx (v := BitVec.ofNat 64 p) ?_ ?_
          · exact (ha_hi32_read (j := o + 1) rfl rfl).trans (congrArg (BitVec.ofNat 64) hD.list)
          xstep 1
          refine ha_wpS_rcx (v := BitVec.ofNat 64 cv.lps.length) ?_ ?_
          · exact (ha_lo32_read (j := p) (by first | omega |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega))).trans (by rw [hD.count])
          refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
            (hb_slot_read (a := s.regs.rsp.toBitVec) (sl := sl3) 1 rfl (by xent) (by omega))
            (hb_slot_acc hsr (by decide)))) WrM.reg64 ?_
          refine ha_wpS_rsi (v := BitVec.ofNat 64 cur) ?_ ?_
          · exact hS0
          refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
            (hb_unit_read (a := s.regs.r15.toBitVec) (idx := BitVec.ofNat 64 cur) (by xent) (by rw [hcur64]; omega))
            (hb_unit_acc hcur64 hwB' (by omega) hcur32))) WrM.reg32 ?_
          refine ha_wpS_rsi (v := BitVec.ofNat 64 us) ?_ ?_
          · exact ha_unit_hi hcur64 hfl hnm32 hus32
          have hus64 : (BitVec.ofNat 64 us).toNat = us := by
            rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hus32 (by decide))
          refine wpS_cmp RdM.reg64 (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
            (hb_count_read (a := s.regs.r15.toBitVec) (idx := BitVec.ofNat 64 us) hus64 (by xent) hus3)
            (hb_count_acc hus64 hwB' hus3 hus32))) ?_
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
            xcut (.s y g w u (.disp sl3 false hintA hA false hint cur φ'))
            · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hl3, hbx, hbp, hHA, hSA3, ⟨hhd, hlc, hu, hh, hD.bound⟩, slotsL_false _ hS0, (Nat.le_trans hφ' hφc), hrep, hacc⟩⟩
            · simp only [CutMemL, FrameL, KCells, StoreCells2]
              rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
              simp only [Env.EnvCells]
              rw [← h14s]
              xsep hm
            all_goals (first | omega | (simp only [sMeas]; omega))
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
            xcut (.s y g w u (.disp sl3 false hintA hA true hint cur φ'))
            · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hl3, hbx, hbp, hHA, hSA3, ⟨hhd, hlc, hu, hh, hD.bound⟩, slotsL_true _ hS0 hS3 hS4 hS5, (Nat.le_trans hφ' hφc), hrep, hacc⟩⟩
            · simp only [CutMemL, FrameL, KCells, StoreCells2]
              rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
              simp only [Env.EnvCells]
              rw [← h14s]
              xsep hm
            all_goals (first | omega | (simp only [sMeas]; omega))
      ·
        have ho6 := hok.1
        have hle : o + 6 ≤ y.x.env.rws.length := Nat.le_trans ho6 her.rt_le
        have hgeo := her.rb_geom
        have ho32 : o < 2 ^ 32 := by have := her.rws_len; have h2 : ConLecheX86.Prove.Env.RECW < 2 ^ 32 := (by decide); omega
        have h8o : (BitVec.ofNat 64 (8 * o)).toNat = 8 * o := by simp only [BitVec.toNat_ofNat]; omega
        have h8 : (BitVec.ofNat 64 (8 * o)).toNat / 8 = o := by rw [h8o]; omega
        rw [ha_regs_eq hra hrd]
        rw [hra] at hne0
        have hoW : (y.x.env.rb + BitVec.ofNat 64 (8 * o) - y.x.env.rb).toNat = 8 * o := by
          rw [X86WP.bv_add_sub_cancel_left, h8o]
        have aW : RdOK (y.x.env.rb + BitVec.ofNat 64 (8 * o)) 2 := (RdOK.of_wr hwR).within (by rw [hoW]; omega)
        xnorm
        refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_lo (w := .W16) (a := y.x.env.rb) (ws := y.x.env.rws) (i := o) (by xent) hoW (by omega)) (fun rdW => ?_)
        bv_hiddenK (xstep 10)
        rotate_right 1
        have hoH : (y.x.env.rb + BitVec.ofNat 64 (8 * o) + 12#64 - y.x.env.rb).toNat = 8 * (o + 1) + 4 := by
          rw [BitVec.add_assoc, X86WP.bv_add_sub_cancel_left, BitVec.toNat_add, h8o]; simp only [BitVec.toNat_ofNat]; omega
        have aH : RdOK (y.x.env.rb + BitVec.ofNat 64 (8 * o) + 12#64) 4 := (RdOK.of_wr hwR).within (by rw [hoH]; omega)
        refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_hi (a := y.x.env.rb) (ws := y.x.env.rws) (i := o + 1) (by xent) hoH (by omega)) (fun rdH => ?_)
        bv_hiddenK (xstep 1)
        rotate_left 1
        all_goals try (rename_i h0; exact absurd h0 hne0)
        ·
          rename_i hk2
          rw [byte8] at hk2
          have hk2' : fld (y.x.env.rws.getD o 0#64) 0 8 ≠ 2 := fun h => by rw [h] at hk2; exact absurd hk2 (by decide)
          have hnd := ha_kind_ndefn hok.2.2.2.2 hk2'
          obtain ⟨hu, hh⟩ := head_nodefn (fe := y.fe) (σ := y.σ) hhd hvc
            (by intro cv val h hh; rw [hfv] at hh; exact hnd cv val h (Option.some.inj hh))
          xcut (.s y g w u (.disp [v0, v1, v2, v3, v4, v5, v6, v7] false hintA hA false .opaque cur φ'))
          · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, hHA, hSA', ⟨hhd, hlc, hu, hh, by decide⟩, slotsL_false _ hslot, (Nat.le_trans hφ' hφc), hrep, hacc⟩⟩
          · simp only [CutMemL, FrameL, KCells, StoreCells2]
            rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
            simp only [Env.EnvCells]
            rw [← h14s]
            xsep hm
          all_goals (first | omega | (simp only [sMeas]; omega))
        ·
          have hk2 : BitVec.setWidth 8 (y.x.env.rws.getD o 0#64) = 2#8 := by assumption
          rw [byte8] at hk2
          have hk2' : fld (y.x.env.rws.getD o 0#64) 0 8 = 2 := (ha_ofNat8_inj (ha_fld_lt _ 0 8) (by decide)).mp hk2
          obtain ⟨cv, val, hint, p, rfl, hD⟩ := rec_defn hok her.rt_le hk2'
          have hu' := (head_defn (fe := y.fe) (σ := y.σ) hhd hvc hfv hLs).1
          have hh := (head_defn (fe := y.fe) (σ := y.σ) hhd hvc hfv hLs).2
          try rw [h8]
          generalize hL3 : ([v0, v1, v2, v3, v4, v5, v6, v7].set 6 (X86WP.Heap.putW ([v0, v1, v2, v3, v4, v5, v6, v7].getD 6 0#64) 0 .W32
              (BitVec.setWidth 32 (BitVec.setWidth 16 (y.x.env.rws.getD o 0#64))))).set 7 ((y.x.env.rb + BitVec.ofNat 64 (8 * o) - y.x.env.eb).sshiftRight 3) = sl3
          obtain ⟨hl3, hg3, hg4, hgk⟩ := two_sets (l := [v0, v1, v2, v3, v4, v5, v6, v7]) (i := 6) (j := 7)
            (a := X86WP.Heap.putW ([v0, v1, v2, v3, v4, v5, v6, v7].getD 6 0#64) 0 .W32 (BitVec.setWidth 32 (BitVec.setWidth 16 (y.x.env.rws.getD o 0#64)))) (b := ((y.x.env.rb + BitVec.ofNat 64 (8 * o) - y.x.env.eb).sshiftRight 3))
            rfl (by decide) (by decide) (by decide)
          rw [hL3] at hl3 hg3 hg4 hgk
          have hS0 : sl3.getD 1 0#64 = BitVec.ofNat 64 cur := (hgk 1 (by decide) (by decide)).trans hslot
          have hS3 : BitVec.setWidth 32 (sl3.getD (3 + 3 * 1) 0#64) = BitVec.ofNat 32 (2 + 256 * hcode hint) := by
            rw [show 3 + 3 * 1 = 6 from rfl, hg3]; exact (put32 _ _).trans (kh32 hk2' hD.code)
          have hS4 : hcode hint = 2 → PlaceAt (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x.env (sl3.getD (4 + 3 * 1) 0#64) (hht hint) := by
            intro hc2
            rw [show 4 + 3 * 1 = 7 from rfl, hg4]
            exact ⟨y.x.env, HEq.rfl, place_of_ovl her.rb_eb hle (hD.height hc2)⟩
          have hS5 : ValOf (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe y.σ y.x.env (sl3.getD (4 + 3 * 1) 0#64) hint cur := by
            refine ⟨_, _, _, _, hvc, hfv, ?_⟩
            rw [show 4 + 3 * 1 = 7 from rfl, hg4]
            exact ⟨y.x.env, HEq.rfl, rec_of_ovl her.rb_eb hle (defn_val hok)⟩
          have hSA3 := slots_keep (hgk 0 (by decide) (by decide)) (hgk 3 (by decide) (by decide)) (hgk 4 (by decide) (by decide)) hSA'
          clear hL3
          have hp32 := hD.list_lt
          have hp64 : (BitVec.ofNat 64 p).toNat = p := by simp only [BitVec.toNat_ofNat]; omega
          have hpl := hD.list_in
          have hlps32 := hD.count_lt
          refine ha_wpS_rcx (v := BitVec.ofNat 64 p) ?_ ?_
          · exact (ha_hi32_read (j := o + 1) rfl rfl).trans (congrArg (BitVec.ofNat 64) hD.list)
          xstep 1
          refine ha_wpS_rcx (v := BitVec.ofNat 64 cv.lps.length) ?_ ?_
          · exact (ha_lo32_read (j := p) (by first | omega |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega))).trans (by rw [hD.count])
          refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
            (hb_slot_read (a := s.regs.rsp.toBitVec) (sl := sl3) 1 rfl (by xent) (by omega))
            (hb_slot_acc hsr (by decide)))) WrM.reg64 ?_
          refine ha_wpS_rsi (v := BitVec.ofNat 64 cur) ?_ ?_
          · exact hS0
          refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
            (hb_unit_read (a := s.regs.r15.toBitVec) (idx := BitVec.ofNat 64 cur) (by xent) (by rw [hcur64]; omega))
            (hb_unit_acc hcur64 hwB' (by omega) hcur32))) WrM.reg32 ?_
          refine ha_wpS_rsi (v := BitVec.ofNat 64 us) ?_ ?_
          · exact ha_unit_hi hcur64 hfl hnm32 hus32
          have hus64 : (BitVec.ofNat 64 us).toNat = us := by
            rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hus32 (by decide))
          refine wpS_cmp RdM.reg64 (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
            (hb_count_read (a := s.regs.r15.toBitVec) (idx := BitVec.ofNat 64 us) hus64 (by xent) hus3)
            (hb_count_acc hus64 hwB' hus3 hus32))) ?_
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
            xcut (.s y g w u (.disp sl3 false hintA hA false hint cur φ'))
            · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hl3, hbx, hbp, hHA, hSA3, ⟨hhd, hlc, hu, hh, hD.bound⟩, slotsL_false _ hS0, (Nat.le_trans hφ' hφc), hrep, hacc⟩⟩
            · simp only [CutMemL, FrameL, KCells, StoreCells2]
              rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
              simp only [Env.EnvCells]
              rw [← h14s]
              xsep hm
            all_goals (first | omega | (simp only [sMeas]; omega))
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
            xcut (.s y g w u (.disp sl3 false hintA hA true hint cur φ'))
            · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hl3, hbx, hbp, hHA, hSA3, ⟨hhd, hlc, hu, hh, hD.bound⟩, slotsL_true _ hS0 hS3 hS4 hS5, (Nat.le_trans hφ' hφc), hrep, hacc⟩⟩
            · simp only [CutMemL, FrameL, KCells, StoreCells2]
              rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
              simp only [Env.EnvCells]
              rw [← h14s]
              xsep hm
            all_goals (first | omega | (simp only [sMeas]; omega))

set_option maxRecDepth 2000 in
set_option maxHeartbeats 16000000 in
/-- **The look-up out of line**: `env_find`'s answer; no constant: on without it; else its record, of ENV or of the overlay. -/
theorem s_efB_t (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW nu n) (xL : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (g : G (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (w u : BitVec 64) (sl : List (BitVec 64)) (hintA : ReducibilityHint) (hA φc cur nm us : Nat) (c0 : CInfoH) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n xL R ra t).Region ((lazyLC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n).Outcome 0 xL R ra t)
      (.s y g w u (.efB sl true hintA hA φc cur nm us c0)) := by
  xenter hk
  obtain ⟨hctx, h13, ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, hrdi, hslot, hhd, hlc, hvc, hHA, hSA', hφc, hrep, hacc⟩⟩ := hpre
  have hsl : cStackSlack = 331776 := rfl
  have ht104 : 104 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  have h14s : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have hwf := hrep.1.wf
  have hspc := span_of_viewE hrep.1 hvc
  have hcur1 : 1 ≤ cur := hspc.1
  have hcur32 : cur < 2 ^ 32 := hspc.2.2.2
  have hcur64 : (BitVec.ofNat 64 cur).toNat = cur := by rw [BitVec.toNat_ofNat]; omega
  obtain ⟨⟨hwS0, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hwB' : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact hwB
  obtain ⟨-, -, hnm32, hus32, hfl⟩ := ha_viewE_const2 hrep.1 hvc
  have hc8 : cur + 8 ≤ y.x.img.us.length := by
    have hcend := (ConLecheX86.Prove.Store.live_facts2 hrep.1 hvc).2.2.2.1
    have hu8 : (Node.e (NodeE.const nm us)).units = 8 := by simp [Node.units, Node.small, Node.words]
    rw [hu8] at hcend; exact hcend
  obtain ⟨hnmlt, ⟨nv, hvn⟩, ⟨L, hL⟩⟩ := ha_const_parts hwf hvc
  have her : ConLecheX86.F2.Prove.Env.EnvRep y.σ.store y.fe y.x.img y.x.env := hrep.2.2.1.1
  have hwE : WrOK y.x.env.eb (8 * y.x.env.ews.length) := hacc.2.2.1.1
  have hwR : WrOK y.x.env.rb (8 * y.x.env.rws.length) := hacc.2.2.1.2.2.2
  have hlsw := ha_viewLs_len2 hrep.1 hL
  have hlw4 := ha_viewLs_len_lt2 hrep.1 hL
  have hus3 : us + 3 < y.x.img.us.length := by have := hlsw.2.1; have := hlsw.2.2; omega
  have hLs : y.σ.store.lsLen? us = some L.length := by simp [Store.lsLen?, hL]
  obtain ⟨hlw, hlw2, hlw3⟩ := hlsw
  have harea' : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 112) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at this
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, rfl⟩ := list8 hlen
  simp only [CutMemL, FrameL, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s] at hmem ⊢
  rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl] at hmem ⊢
  simp only [Env.EnvCells] at hmem ⊢
  rw [← h14s] at hmem ⊢
  have hSt : RdOK s.regs.r14.toBitVec 4096 := by rw [h14s]; exact RdOK.of_wr hwS0
  have hrdEb : RdOK (s.regs.r14.toBitVec + 1248#64) 8 := by
    refine RdOK.within hSt ?_
    rw [X86WP.bv_add_sub_cancel_left]
    simp only [BitVec.toNat_ofNat]; omega
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard (by omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
  xrunH hk
  refine F2.Prove.F7.wpS_callEnvFind W (F := ?F2) (by xtgt) hc.stepc.find y y.x y.σ φc emp nm ?hmem ?h14
    ?h15 ?hrdi ⟨nv, hvn⟩ hrep ?hφ hacc ?harea ?hlo8 ?hal ?hdf ?hret ?hend
  case hmem =>
    simp only [KAt, KCells, StoreCells2]
    rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env = Env.EnvCells y.S y.x.env from rfl]
    simp only [Env.EnvCells]
    rw [← h15s, ← h14s]; xent
  case h14 => exact h14s
  case h15 => exact h15s
  case hrdi => exact hrdi
  case hφ => have : fuelTop = 4611686018427387904 := rfl; omega
  case harea => exact harea'
  case hlo8 => show y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (lazyLC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW hg' h14 h15 hkept
      (by first | exact any_absorb hm' | exact any_absorb (any_absorb hm') |
        exact any_absorb (any_absorb (any_absorb hm')))))
  case hret =>
    intro s2 φ' hφ' hfa hrdi2 h9 h10 h11
    simp only [KAt, KCells, StoreCells2]
    rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env = Env.EnvCells y.S y.x.env from rfl, ← h15s]
    simp only [Env.EnvCells]
    rw [← h14s]
    cases hfv : y.fe.findV y.σ.store nm with
    | none =>
      simp only [FindAns, hfv] at hfa
      obtain ⟨hr0, hd0⟩ := hfa
      obtain ⟨hu, hh⟩ := head_nodefn (fe := y.fe) (σ := y.σ) hhd hvc
        (by intro cv val h hh; rw [hfv] at hh; cases hh)
      rw [ha_regs_eq hr0 hd0]
      xrunH hk
      xcut (.s y g w u (.disp [v0, v1, v2, v3, v4, v5, v6, v7] true hintA hA false .opaque cur φ'))
      · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, hHA, hSA', ⟨hhd, hlc, hu, hh, by decide⟩, slotsL_false _ hslot, (Nat.le_trans hφ' hφc), hrep, hacc⟩⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]
        rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
        simp only [Env.EnvCells]
        rw [← h14s]
        xsep hm
      all_goals (first | omega | (simp only [sMeas]; omega))
    | some c =>
      simp only [FindAns, hfv] at hfa
      have hne0 := ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero her hfa
      obtain ⟨o, ⟨hra, hrd, hok⟩ | ⟨hra, hrd, hok⟩⟩ := hfa
      ·
        have ho6 := hok.1
        have hle : o + 6 ≤ y.x.env.ews.length := Nat.le_trans ho6 her.et_le
        have hgeo := her.eb_geom
        have ho32 : o < 2 ^ 32 := by have := her.ews_cap; omega
        have h8o : (BitVec.ofNat 64 (8 * o)).toNat = 8 * o := by simp only [BitVec.toNat_ofNat]; omega
        have h8 : (BitVec.ofNat 64 (8 * o)).toNat / 8 = o := by rw [h8o]; omega
        rw [ha_regs_eq hra hrd]
        rw [hra] at hne0
        have hoW : (y.x.env.eb + BitVec.ofNat 64 (8 * o) - y.x.env.eb).toNat = 8 * o := by
          rw [X86WP.bv_add_sub_cancel_left, h8o]
        have aW : RdOK (y.x.env.eb + BitVec.ofNat 64 (8 * o)) 2 := (RdOK.of_wr hwE).within (by rw [hoW]; omega)
        xnorm
        refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_lo (w := .W16) (a := y.x.env.eb) (ws := y.x.env.ews) (i := o) (by xent) hoW (by omega)) (fun rdW => ?_)
        bv_hiddenK (xstep 10)
        rotate_right 1
        have hoH : (y.x.env.eb + BitVec.ofNat 64 (8 * o) + 12#64 - y.x.env.eb).toNat = 8 * (o + 1) + 4 := by
          rw [BitVec.add_assoc, X86WP.bv_add_sub_cancel_left, BitVec.toNat_add, h8o]; simp only [BitVec.toNat_ofNat]; omega
        have aH : RdOK (y.x.env.eb + BitVec.ofNat 64 (8 * o) + 12#64) 4 := (RdOK.of_wr hwE).within (by rw [hoH]; omega)
        refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_hi (a := y.x.env.eb) (ws := y.x.env.ews) (i := o + 1) (by xent) hoH (by omega)) (fun rdH => ?_)
        bv_hiddenK (xstep 1)
        rotate_left 1
        all_goals try (rename_i h0; exact absurd h0 hne0)
        ·
          rename_i hk2
          rw [byte8] at hk2
          have hk2' : fld (y.x.env.ews.getD o 0#64) 0 8 ≠ 2 := fun h => by rw [h] at hk2; exact absurd hk2 (by decide)
          have hnd := ha_kind_ndefn hok.2.2.2.2 hk2'
          obtain ⟨hu, hh⟩ := head_nodefn (fe := y.fe) (σ := y.σ) hhd hvc
            (by intro cv val h hh; rw [hfv] at hh; exact hnd cv val h (Option.some.inj hh))
          xcut (.s y g w u (.disp [v0, v1, v2, v3, v4, v5, v6, v7] true hintA hA false .opaque cur φ'))
          · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, hHA, hSA', ⟨hhd, hlc, hu, hh, by decide⟩, slotsL_false _ hslot, (Nat.le_trans hφ' hφc), hrep, hacc⟩⟩
          · simp only [CutMemL, FrameL, KCells, StoreCells2]
            rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
            simp only [Env.EnvCells]
            rw [← h14s]
            xsep hm
          all_goals (first | omega | (simp only [sMeas]; omega))
        ·
          have hk2 : BitVec.setWidth 8 (y.x.env.ews.getD o 0#64) = 2#8 := by assumption
          rw [byte8] at hk2
          have hk2' : fld (y.x.env.ews.getD o 0#64) 0 8 = 2 := (ha_ofNat8_inj (ha_fld_lt _ 0 8) (by decide)).mp hk2
          obtain ⟨cv, val, hint, p, rfl, hD⟩ := rec_defn hok her.et_le hk2'
          have hu' := (head_defn (fe := y.fe) (σ := y.σ) hhd hvc hfv hLs).1
          have hh := (head_defn (fe := y.fe) (σ := y.σ) hhd hvc hfv hLs).2
          try rw [h8]
          generalize hL3 : ([v0, v1, v2, v3, v4, v5, v6, v7].set 6 (X86WP.Heap.putW ([v0, v1, v2, v3, v4, v5, v6, v7].getD 6 0#64) 0 .W32
              (BitVec.setWidth 32 (BitVec.setWidth 16 (y.x.env.ews.getD o 0#64))))).set 7 ((BitVec.ofNat 64 (8 * o)).sshiftRight 3) = sl3
          obtain ⟨hl3, hg3, hg4, hgk⟩ := two_sets (l := [v0, v1, v2, v3, v4, v5, v6, v7]) (i := 6) (j := 7)
            (a := X86WP.Heap.putW ([v0, v1, v2, v3, v4, v5, v6, v7].getD 6 0#64) 0 .W32 (BitVec.setWidth 32 (BitVec.setWidth 16 (y.x.env.ews.getD o 0#64)))) (b := ((BitVec.ofNat 64 (8 * o)).sshiftRight 3))
            rfl (by decide) (by decide) (by decide)
          rw [hL3] at hl3 hg3 hg4 hgk
          have hS0 : sl3.getD 1 0#64 = BitVec.ofNat 64 cur := (hgk 1 (by decide) (by decide)).trans hslot
          have hS3 : BitVec.setWidth 32 (sl3.getD (3 + 3 * 1) 0#64) = BitVec.ofNat 32 (2 + 256 * hcode hint) := by
            rw [show 3 + 3 * 1 = 6 from rfl, hg3]; exact (put32 _ _).trans (kh32 hk2' hD.code)
          have hS4 : hcode hint = 2 → PlaceAt (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x.env (sl3.getD (4 + 3 * 1) 0#64) (hht hint) := by
            intro hc2
            rw [show 4 + 3 * 1 = 7 from rfl, hg4]
            exact ⟨y.x.env, HEq.rfl, place_of_env_sar ho32 hle (hD.height hc2)⟩
          have hS5 : ValOf (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe y.σ y.x.env (sl3.getD (4 + 3 * 1) 0#64) hint cur := by
            refine ⟨_, _, _, _, hvc, hfv, ?_⟩
            rw [show 4 + 3 * 1 = 7 from rfl, hg4]
            exact ⟨y.x.env, HEq.rfl, rec_of_env_sar ho32 hle (defn_val hok)⟩
          have hSA3 := slots_keep (hgk 0 (by decide) (by decide)) (hgk 3 (by decide) (by decide)) (hgk 4 (by decide) (by decide)) hSA'
          clear hL3
          have hp32 := hD.list_lt
          have hp64 : (BitVec.ofNat 64 p).toNat = p := by simp only [BitVec.toNat_ofNat]; omega
          have hpl := hD.list_in
          have hlps32 := hD.count_lt
          refine ha_wpS_rcx (v := BitVec.ofNat 64 p) ?_ ?_
          · exact (ha_hi32_read (j := o + 1) rfl rfl).trans (congrArg (BitVec.ofNat 64) hD.list)
          xstep 1
          refine ha_wpS_rcx (v := BitVec.ofNat 64 cv.lps.length) ?_ ?_
          · exact (ha_lo32_read (j := p) (by first | omega |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega))).trans (by rw [hD.count])
          refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
            (hb_slot_read (a := s.regs.rsp.toBitVec) (sl := sl3) 1 rfl (by xent) (by omega))
            (hb_slot_acc hsr (by decide)))) WrM.reg64 ?_
          refine ha_wpS_rsi (v := BitVec.ofNat 64 cur) ?_ ?_
          · exact hS0
          refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
            (hb_unit_read (a := s.regs.r15.toBitVec) (idx := BitVec.ofNat 64 cur) (by xent) (by rw [hcur64]; omega))
            (hb_unit_acc hcur64 hwB' (by omega) hcur32))) WrM.reg32 ?_
          refine ha_wpS_rsi (v := BitVec.ofNat 64 us) ?_ ?_
          · exact ha_unit_hi hcur64 hfl hnm32 hus32
          have hus64 : (BitVec.ofNat 64 us).toNat = us := by
            rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hus32 (by decide))
          refine wpS_cmp RdM.reg64 (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
            (hb_count_read (a := s.regs.r15.toBitVec) (idx := BitVec.ofNat 64 us) hus64 (by xent) hus3)
            (hb_count_acc hus64 hwB' hus3 hus32))) ?_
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
            xcut (.s y g w u (.disp sl3 true hintA hA false hint cur φ'))
            · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hl3, hbx, hbp, hHA, hSA3, ⟨hhd, hlc, hu, hh, hD.bound⟩, slotsL_false _ hS0, (Nat.le_trans hφ' hφc), hrep, hacc⟩⟩
            · simp only [CutMemL, FrameL, KCells, StoreCells2]
              rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
              simp only [Env.EnvCells]
              rw [← h14s]
              xsep hm
            all_goals (first | omega | (simp only [sMeas]; omega))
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
            xcut (.s y g w u (.disp sl3 true hintA hA true hint cur φ'))
            · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hl3, hbx, hbp, hHA, hSA3, ⟨hhd, hlc, hu, hh, hD.bound⟩, slotsL_true _ hS0 hS3 hS4 hS5, (Nat.le_trans hφ' hφc), hrep, hacc⟩⟩
            · simp only [CutMemL, FrameL, KCells, StoreCells2]
              rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
              simp only [Env.EnvCells]
              rw [← h14s]
              xsep hm
            all_goals (first | omega | (simp only [sMeas]; omega))
      ·
        have ho6 := hok.1
        have hle : o + 6 ≤ y.x.env.rws.length := Nat.le_trans ho6 her.rt_le
        have hgeo := her.rb_geom
        have ho32 : o < 2 ^ 32 := by have := her.rws_len; have h2 : ConLecheX86.Prove.Env.RECW < 2 ^ 32 := (by decide); omega
        have h8o : (BitVec.ofNat 64 (8 * o)).toNat = 8 * o := by simp only [BitVec.toNat_ofNat]; omega
        have h8 : (BitVec.ofNat 64 (8 * o)).toNat / 8 = o := by rw [h8o]; omega
        rw [ha_regs_eq hra hrd]
        rw [hra] at hne0
        have hoW : (y.x.env.rb + BitVec.ofNat 64 (8 * o) - y.x.env.rb).toNat = 8 * o := by
          rw [X86WP.bv_add_sub_cancel_left, h8o]
        have aW : RdOK (y.x.env.rb + BitVec.ofNat 64 (8 * o)) 2 := (RdOK.of_wr hwR).within (by rw [hoW]; omega)
        xnorm
        refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_lo (w := .W16) (a := y.x.env.rb) (ws := y.x.env.rws) (i := o) (by xent) hoW (by omega)) (fun rdW => ?_)
        bv_hiddenK (xstep 10)
        rotate_right 1
        have hoH : (y.x.env.rb + BitVec.ofNat 64 (8 * o) + 12#64 - y.x.env.rb).toNat = 8 * (o + 1) + 4 := by
          rw [BitVec.add_assoc, X86WP.bv_add_sub_cancel_left, BitVec.toNat_add, h8o]; simp only [BitVec.toNat_ofNat]; omega
        have aH : RdOK (y.x.env.rb + BitVec.ofNat 64 (8 * o) + 12#64) 4 := (RdOK.of_wr hwR).within (by rw [hoH]; omega)
        refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_hi (a := y.x.env.rb) (ws := y.x.env.rws) (i := o + 1) (by xent) hoH (by omega)) (fun rdH => ?_)
        bv_hiddenK (xstep 1)
        rotate_left 1
        all_goals try (rename_i h0; exact absurd h0 hne0)
        ·
          rename_i hk2
          rw [byte8] at hk2
          have hk2' : fld (y.x.env.rws.getD o 0#64) 0 8 ≠ 2 := fun h => by rw [h] at hk2; exact absurd hk2 (by decide)
          have hnd := ha_kind_ndefn hok.2.2.2.2 hk2'
          obtain ⟨hu, hh⟩ := head_nodefn (fe := y.fe) (σ := y.σ) hhd hvc
            (by intro cv val h hh; rw [hfv] at hh; exact hnd cv val h (Option.some.inj hh))
          xcut (.s y g w u (.disp [v0, v1, v2, v3, v4, v5, v6, v7] true hintA hA false .opaque cur φ'))
          · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, hHA, hSA', ⟨hhd, hlc, hu, hh, by decide⟩, slotsL_false _ hslot, (Nat.le_trans hφ' hφc), hrep, hacc⟩⟩
          · simp only [CutMemL, FrameL, KCells, StoreCells2]
            rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
            simp only [Env.EnvCells]
            rw [← h14s]
            xsep hm
          all_goals (first | omega | (simp only [sMeas]; omega))
        ·
          have hk2 : BitVec.setWidth 8 (y.x.env.rws.getD o 0#64) = 2#8 := by assumption
          rw [byte8] at hk2
          have hk2' : fld (y.x.env.rws.getD o 0#64) 0 8 = 2 := (ha_ofNat8_inj (ha_fld_lt _ 0 8) (by decide)).mp hk2
          obtain ⟨cv, val, hint, p, rfl, hD⟩ := rec_defn hok her.rt_le hk2'
          have hu' := (head_defn (fe := y.fe) (σ := y.σ) hhd hvc hfv hLs).1
          have hh := (head_defn (fe := y.fe) (σ := y.σ) hhd hvc hfv hLs).2
          try rw [h8]
          generalize hL3 : ([v0, v1, v2, v3, v4, v5, v6, v7].set 6 (X86WP.Heap.putW ([v0, v1, v2, v3, v4, v5, v6, v7].getD 6 0#64) 0 .W32
              (BitVec.setWidth 32 (BitVec.setWidth 16 (y.x.env.rws.getD o 0#64))))).set 7 ((y.x.env.rb + BitVec.ofNat 64 (8 * o) - y.x.env.eb).sshiftRight 3) = sl3
          obtain ⟨hl3, hg3, hg4, hgk⟩ := two_sets (l := [v0, v1, v2, v3, v4, v5, v6, v7]) (i := 6) (j := 7)
            (a := X86WP.Heap.putW ([v0, v1, v2, v3, v4, v5, v6, v7].getD 6 0#64) 0 .W32 (BitVec.setWidth 32 (BitVec.setWidth 16 (y.x.env.rws.getD o 0#64)))) (b := ((y.x.env.rb + BitVec.ofNat 64 (8 * o) - y.x.env.eb).sshiftRight 3))
            rfl (by decide) (by decide) (by decide)
          rw [hL3] at hl3 hg3 hg4 hgk
          have hS0 : sl3.getD 1 0#64 = BitVec.ofNat 64 cur := (hgk 1 (by decide) (by decide)).trans hslot
          have hS3 : BitVec.setWidth 32 (sl3.getD (3 + 3 * 1) 0#64) = BitVec.ofNat 32 (2 + 256 * hcode hint) := by
            rw [show 3 + 3 * 1 = 6 from rfl, hg3]; exact (put32 _ _).trans (kh32 hk2' hD.code)
          have hS4 : hcode hint = 2 → PlaceAt (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x.env (sl3.getD (4 + 3 * 1) 0#64) (hht hint) := by
            intro hc2
            rw [show 4 + 3 * 1 = 7 from rfl, hg4]
            exact ⟨y.x.env, HEq.rfl, place_of_ovl her.rb_eb hle (hD.height hc2)⟩
          have hS5 : ValOf (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe y.σ y.x.env (sl3.getD (4 + 3 * 1) 0#64) hint cur := by
            refine ⟨_, _, _, _, hvc, hfv, ?_⟩
            rw [show 4 + 3 * 1 = 7 from rfl, hg4]
            exact ⟨y.x.env, HEq.rfl, rec_of_ovl her.rb_eb hle (defn_val hok)⟩
          have hSA3 := slots_keep (hgk 0 (by decide) (by decide)) (hgk 3 (by decide) (by decide)) (hgk 4 (by decide) (by decide)) hSA'
          clear hL3
          have hp32 := hD.list_lt
          have hp64 : (BitVec.ofNat 64 p).toNat = p := by simp only [BitVec.toNat_ofNat]; omega
          have hpl := hD.list_in
          have hlps32 := hD.count_lt
          refine ha_wpS_rcx (v := BitVec.ofNat 64 p) ?_ ?_
          · exact (ha_hi32_read (j := o + 1) rfl rfl).trans (congrArg (BitVec.ofNat 64) hD.list)
          xstep 1
          refine ha_wpS_rcx (v := BitVec.ofNat 64 cv.lps.length) ?_ ?_
          · exact (ha_lo32_read (j := p) (by first | omega |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega))).trans (by rw [hD.count])
          refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
            (hb_slot_read (a := s.regs.rsp.toBitVec) (sl := sl3) 1 rfl (by xent) (by omega))
            (hb_slot_acc hsr (by decide)))) WrM.reg64 ?_
          refine ha_wpS_rsi (v := BitVec.ofNat 64 cur) ?_ ?_
          · exact hS0
          refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
            (hb_unit_read (a := s.regs.r15.toBitVec) (idx := BitVec.ofNat 64 cur) (by xent) (by rw [hcur64]; omega))
            (hb_unit_acc hcur64 hwB' (by omega) hcur32))) WrM.reg32 ?_
          refine ha_wpS_rsi (v := BitVec.ofNat 64 us) ?_ ?_
          · exact ha_unit_hi hcur64 hfl hnm32 hus32
          have hus64 : (BitVec.ofNat 64 us).toNat = us := by
            rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hus32 (by decide))
          refine wpS_cmp RdM.reg64 (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
            (hb_count_read (a := s.regs.r15.toBitVec) (idx := BitVec.ofNat 64 us) hus64 (by xent) hus3)
            (hb_count_acc hus64 hwB' hus3 hus32))) ?_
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
            xcut (.s y g w u (.disp sl3 true hintA hA false hint cur φ'))
            · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hl3, hbx, hbp, hHA, hSA3, ⟨hhd, hlc, hu, hh, hD.bound⟩, slotsL_false _ hS0, (Nat.le_trans hφ' hφc), hrep, hacc⟩⟩
            · simp only [CutMemL, FrameL, KCells, StoreCells2]
              rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
              simp only [Env.EnvCells]
              rw [← h14s]
              xsep hm
            all_goals (first | omega | (simp only [sMeas]; omega))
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
            xcut (.s y g w u (.disp sl3 true hintA hA true hint cur φ'))
            · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hl3, hbx, hbp, hHA, hSA3, ⟨hhd, hlc, hu, hh, hD.bound⟩, slotsL_true _ hS0 hS3 hS4 hS5, (Nat.le_trans hφ' hφc), hrep, hacc⟩⟩
            · simp only [CutMemL, FrameL, KCells, StoreCells2]
              rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
              simp only [Env.EnvCells]
              rw [← h14s]
              xsep hm
            all_goals (first | omega | (simp only [sMeas]; omega))

theorem s_efB (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW nu n) (xL : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (g : G (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (w u : BitVec 64) (sl : List (BitVec 64)) (ua : Bool) (hintA : ReducibilityHint) (hA φc cur nm us : Nat) (c : CInfoH) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n xL R ra t).Region ((lazyLC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n).Outcome 0 xL R ra t)
      (.s y g w u (.efB sl ua hintA hA φc cur nm us c)) := by
  cases ua
  · exact s_efB_f K UW W hk hnu hc xL R ra t y g w u sl hintA hA φc cur nm us c
  · exact s_efB_t K UW W hk hnu hc xL R ra t y g w u sl hintA hA φc cur nm us c

end RegionsW

end ConLecheX86.F2.Prove.F7.Lazy
