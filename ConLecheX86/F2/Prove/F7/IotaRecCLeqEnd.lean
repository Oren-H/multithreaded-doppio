import ConLecheX86.F2.Prove.F7.IotaRecC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName BufOK BufCells BufAcc hs)

namespace ConLecheX86.F2.Prove.F7.IotaRec.RC
open_if_ns ConLecheX86.Prove.F7.IotaRec.RC
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

open_if_ns ConLecheX86.F2.Prove.F7

/-! ## The model of region C -/

section LeqR

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 8000000 in
theorem r_leqend {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (uL : List Handle) :
    (cutsC W K n x R ra t).Region (Post W K n x R ra t) (.leqend g uL) := by
  xenter hk
  have hc := hpre.1
  obtain ⟨⟨hin, hfrb, hmb, hmb2, hmn, hlim, h18, h19, hlvs, hhs, hlv, hus, husl, hlb, h12⟩, hsplb, h23, huL,
    hrun⟩ := hpre
  obtain ⟨harea, hfw, hB, hS, hwB, hacc, hxacc, hregs, hslack, hlimt, hfb⟩ := inpre_facts W K n x t hin
  have hin0 := hin
  obtain ⟨hT, hbp, hsp, h14, h15, hdf, hkept, hal, hlo, hsf, hrep, hgeo, hext, hφ, hext_pk, hfr, hfe, hra⟩ := hin0
  have hra' : ConLecheX86.Prove.F7.IotaRec.RecArea g.xc.env x.a.base g.aws g.alim := by rw [hgeo.2.2.1]; exact hra.1
  obtain ⟨Rst, hKC⟩ := kcells_open W (S := x.S) (B := x.B) hra'
  have h18' : g.fr.getD 18 0#64 = g.lb := h18
  have hmbf := hmb.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hlimA, hwA, hgA⟩ := area_split hra' hrep.2.2.1.1 (hacc.2.2.1 : EnvAcc g.xc.env)
  obtain ⟨-, -, -, -, hfa⟩ := hmb.2.1
  have h17 : g.fr.getD 17 0#64 = ConLecheX86.Prove.F7.IotaRec.fireAddr x.a.base (fld (g.aws.getD (g.rw + 1) 0) 32 32) := hfrb.2.1
  have hfz := fire_zero (base := x.a.base) hfa hgA hlimA
  have hs3 : g.fr.getD 3 0#64 = x.a.buf := hfe.2.2.2.1
  have hs6 : (g.fr.getD 6 0#64).toNat = x.a.mI := hfe.2.2.2.2.2.1
  have hs13 : (g.fr.getD 13 0#64).toNat = g.cnP := hfrb.1.2.2.2.2.2.1
  have hmI : x.a.mI + 1 ≤ x.a.vs.length := hregs.2.2.2.2.2.2.2.2.1
  have hvs32 : x.a.vs.length < 2 ^ 32 := hregs.2.2.2.2.2.2.1.2.2.1
  simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
  rw [hKC, ← hbp, ← hB, ← h18']
  xrun hk
  ·
    rename_i hne
    xcut (.none g)
    · refine ⟨hin, ?_⟩
      rw [hrun, if_neg ?_]
      · rfl
      · intro he
        revert hne; simp only [beq_eq_false_iff_ne, ne_eq]
        intro hne; apply hne; apply BitVec.eq_of_toNat_eq; rw [h12, he]; exact h23.symm
    · have hAB : ConLecheX86.Prove.F7.IotaRec.Buf g.lb g.lvs ∗ ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs ⊢ memRegion g.sp ((fb t).toNat - g.sp.toNat) := by
        rw [hsplb]; exact bufs_region hlb hmbf (by have := (fb t).isLt; omega)
      refine SepProp.Satisfies.mono (SepProp.entails_trans ?_ (inmem_mono W x R ra t g hAB)) hm
      simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
      rw [hKC, ← hbp, ← hB, ← h18']
      xent
  · rename_i heq _ hnz
    have hnl : nlev g = uL.length := by
      have := congrArg BitVec.toNat heq; rw [h12] at this; rw [this]; exact h23
    have hf0 : fld (g.aws.getD (g.rw + 1) 0) 32 32 ≠ 0 := by
      intro h0
      rw [h17] at hnz; unfold ConLecheX86.Prove.F7.IotaRec.fireAddr at hnz; rw [if_pos h0] at hnz
      exact absurd hnz (by decide)
    have hR17 : g.fr.getD 17 0#64 = x.a.base + BitVec.ofNat 64 (8 * fld (g.aws.getD (g.rw + 1) 0) 32 32) := by
      rw [h17]; unfold ConLecheX86.Prove.F7.IotaRec.fireAddr; rw [if_neg hf0]
    have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [hS]; exact hacc.1.1
    simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    rw [show x.S + 56#64 = s.regs.r14.toBitVec + 56#64 by rw [hS]]
    cases hfire : g.rl.fire with
    | plain => rw [hfire] at hfa; exact absurd hfa hf0
    | levels lvls =>
      rw [hfire] at hfa
      obtain ⟨hfp, hfl, hk2, hcnt, -⟩ := hfa
      have hrk : RdOK (g.fr.getD 17 0#64) 1 := rdok_fld0 hwA hR17 (by omega) (by omega)
      refine wpS_rd (rd_byte0v (by xent) hR17 (by omega) hk2) (fun hr0 => ?_)
      have hnest : ∀ lvls pins, g.rl.fire ≠ .nested lvls pins := by
        intro l p hp; rw [hfire] at hp; cases hp
      xrun hk
      · rename_i hbr
        refine deq_plain_exit W K n x R ra t g uL s _ _ ((g.fr.set 20 (g.fr.getD 3 0#64)).getD 13 0#64) hc hsplb hnl
          hrun hnest ?_ rfl rfl rfl rfl rfl hdf hkept ?_
        · rw [show (g.fr.set 20 (g.fr.getD 3 0#64)).getD 13 0#64 = g.fr.getD 13 0#64 from slot_set_ne (by omega), hs13]
          rw [show (g.fr.set 20 (g.fr.getD 3 0#64)).getD 6 0#64 = g.fr.getD 6 0#64 from slot_set_ne (by omega),
            show (g.fr.set 20 (g.fr.getD 3 0#64)).getD 13 0#64 = g.fr.getD 13 0#64 from slot_set_ne (by omega)] at hbr
          simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_add, hs6, hs13,
            BitVec.toNat_ofNat] at hbr
          omega
        · simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
          rw [hKC, ← hbp, ← hB, ← h18', show x.S + 56#64 = s.regs.r14.toBitVec + 56#64 by rw [hS]]
          xent
      · rename_i hbr
        refine deq_plain_exit W K n x R ra t g uL s _ _ ((g.fr.set 20 (g.fr.getD 3 0#64)).getD 6 0#64 + 1#64) hc hsplb
          hnl hrun hnest ?_ rfl rfl rfl rfl rfl hdf hkept ?_
        · rw [show (g.fr.set 20 (g.fr.getD 3 0#64)).getD 6 0#64 = g.fr.getD 6 0#64 from slot_set_ne (by omega)]
          rw [show (g.fr.set 20 (g.fr.getD 3 0#64)).getD 6 0#64 = g.fr.getD 6 0#64 from slot_set_ne (by omega),
            show (g.fr.set 20 (g.fr.getD 3 0#64)).getD 13 0#64 = g.fr.getD 13 0#64 from slot_set_ne (by omega)] at hbr
          simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, hs6, hs13, BitVec.toNat_ofNat] at hbr
          simp only [BitVec.toNat_add, hs6, BitVec.toNat_ofNat]
          omega
        · simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
          rw [hKC, ← hbp, ← hB, ← h18', show x.S + 56#64 = s.regs.r14.toBitVec + 56#64 by rw [hS]]
          xent
    | nested lvls pins =>
      rw [hfire] at hfa
      obtain ⟨hfp, hfl, hk1, hcnt, -, hpl⟩ := hfa
      have hrk : RdOK (g.fr.getD 17 0#64) 1 := rdok_fld0 hwA hR17 (by omega) (by omega)
      have hrc : RdOK (g.fr.getD 17 0#64 + 4#64) 4 := rdok_fld (c := 4) hwA hR17 (by omega) (by omega)
      refine wpS_rd (rd_byte0v (by xent) hR17 (by omega) hk1) (fun hr0 => ?_)
      refine wpS_rd (rd_w32v (by xent) hR17 (by omega) hcnt) (fun hr1 => ?_)
      xstep 6
      have hL32 : lvls.length < 2 ^ 32 := by rw [← hcnt]; unfold ConLecheX86.Prove.Store.fld; exact Nat.mod_lt _ (by decide)
      have hpl1 := hpl.1
      unfold listWords at hpl1
      generalize hM : (BitVec.setWidth 64 (BitVec.ofNat 32 lvls.length) * 4#64 + 7#64 &&& 18446744073709551608#64) = M
      have hMv : M.toNat = 8 * ((lvls.length + 1) / 2) := by
        rw [← hM, ConLecheX86.Prove.F7.IotaRec.RC.mask8]
        have hsw : (BitVec.setWidth 64 (BitVec.ofNat 32 lvls.length) * 4#64 + 7#64).toNat = 4 * lvls.length + 7 := by
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
        rw [hsw]; omega
      have hpo : g.fr.getD 17 0#64 + M + 8#64 = x.a.base + BitVec.ofNat 64 (8 * pinsOff g lvls) := by
        rw [hR17]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hMv, pinsOff]
        omega
      have hpc : fld (g.aws.getD (pinsOff g lvls) 0) 0 32 = pins.length := hpl.2.1
      have hrp : RdOK (g.fr.getD 17 0#64 + M + 8#64) 4 := by
        rw [hpo]; exact rdok_fld0 hwA rfl (by unfold pinsOff; omega) (by omega)
      refine wpS_rd (rd_w32v0 (by xent) hpo (by unfold pinsOff; omega) hpc) (fun hr2 => ?_)
      xrun hk
      all_goals first
        | (xend
           unfold Post iotaRecC; rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
           exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 (by first | rfl | exact hdf) hkept
             (ConLecheX86.Prove.F7.IotaRec.RC.end_any hm (by simp only [KAt, Saved]; xent)))
        | skip
      rename_i _ hb1 hb2 _
      have hP32 : pins.length < 2 ^ 32 := by rw [← hpc]; unfold ConLecheX86.Prove.Store.fld; exact Nat.mod_lt _ (by decide)
      have hrnd : ConLecheX86.Prove.F7.IotaRec.rnd16 pins.length % 16 = 0 ∧ 4 * pins.length ≤ ConLecheX86.Prove.F7.IotaRec.rnd16 pins.length ∧ ConLecheX86.Prove.F7.IotaRec.rnd16 pins.length < 2 ^ 36 := by
        unfold ConLecheX86.Prove.F7.IotaRec.rnd16; omega
      have hrcx : (BitVec.setWidth 64 (BitVec.ofNat 32 pins.length) * 4#64 + 15#64 &&& 18446744073709551600#64) =
          BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 pins.length) := by
        apply BitVec.eq_of_toNat_eq
        rw [ConLecheX86.Prove.F7.IotaRec.RC.mask16]
        have hsw : (BitVec.setWidth 64 (BitVec.ofNat 32 pins.length) * 4#64 + 15#64).toNat = 4 * pins.length + 15 := by
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
        rw [hsw, BitVec.toNat_ofNat]; unfold ConLecheX86.Prove.F7.IotaRec.rnd16; omega
      rw [hrcx] at hb2 ⊢
      have hls : x.lim.toNat ≤ g.sp.toNat := hlim
      have hg2 : ConLecheX86.Prove.F7.IotaRec.rnd16 pins.length ≤ g.sp.toNat - x.lim.toNat := by
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub, BitVec.toNat_ofNat, hsp] at hb2
        have := g.sp.isLt; have := x.lim.isLt
        rw [Nat.mod_eq_of_lt (by omega : ConLecheX86.Prove.F7.IotaRec.rnd16 pins.length < 2 ^ 64)] at hb2
        omega
      obtain ⟨sp', hsp'⟩ : ∃ v, v = s.regs.rsp.toBitVec - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 pins.length) := ⟨_, rfl⟩
      have hspN : sp'.toNat = g.sp.toNat - ConLecheX86.Prove.F7.IotaRec.rnd16 pins.length := by
        rw [hsp', hsp, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ConLecheX86.Prove.F7.IotaRec.rnd16 pins.length < 2 ^ 64)]
        have := g.sp.isLt; omega
      rw [← hsp']
      have hloS : x.lo.toNat ≤ sp'.toNat := by unfold cStackSlack at hslack; omega
      refine ConLecheX86.Prove.F7.IotaRec.RC.exitS_exP (SepProp.entails_trans ?_ (inmem_carve W x R ra t
        { g with fr := (g.fr.set 21 (BitVec.setWidth 64 (BitVec.ofNat 32 pins.length))).set 20 sp' }
        (ConLecheX86.Prove.F7.IotaRec.Buf g.lb g.lvs ∗ ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs) sp' pins.length (by show sp'.toNat + _ = g.sp.toNat; omega) hloS)) ?_
      · simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
        rw [hKC, ← hbp, ← hB, ← h18', show x.S + 56#64 = s.regs.r14.toBitVec + 56#64 by rw [hS]]
        xent
      · intro cur hcur
        refine exit_cut (C := cutsC W K n x R ra t)
          (.pin ({ g with
              fr := (g.fr.set 21 (BitVec.setWidth 64 (BitVec.ofNat 32 pins.length))).set 20 sp', sp := sp' } :
              IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) 0 cur lvls pins) rfl (fun m hm => ⟨?_, hm, by show (2 : Nat) ^ 38 + (2 ^ 33 - 0) < 2 ^ 39; decide⟩)
        refine ⟨⟨⟨hT, hbp, rfl, h14, h15, hdf, hkept, by rw [hspN]; omega, hloS, by rw [hspN]; omega, hrep, hgeo, hext,
          hφ, hext_pk, by simp only [List.length_set]; exact hfr,
          FrE.set (FrE.set hfe (by omega) (by omega) _) (by omega) (by omega) _, hra⟩,
          FrF.set (FrF.set hfrb (by omega) (by omega) _) (by omega) (by omega) _, hmb, hmb2, hmn, by rw [hspN]; omega,
          by rw [slot_set_ne (by omega), slot_set_ne (by omega)]; exact h18,
          by rw [slot_set_ne (by omega), slot_set_ne (by omega)]; exact h19, hlvs, hhs, hlv, hus, husl, hlb, h12⟩,
          hfire, ?_, ?_, ?_, hcur, rfl, Nat.zero_le _, hpo, hpl, fun v hv => by simp [hs] at hv, ?_⟩
        · show slot ((g.fr.set 21 (BitVec.setWidth 64 (BitVec.ofNat 32 pins.length))).set 20 sp') 20 = sp'
          exact slot_set_eq (by simp only [List.length_set]; rw [hfr]; omega)
        · show (slot ((g.fr.set 21 (BitVec.setWidth 64 (BitVec.ofNat 32 pins.length))).set 20 sp') 21).toNat = _
          rw [slot_set_ne (by omega), slot_set_eq (by rw [hfr]; omega)]
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          omega
        · show sp'.toNat + _ = g.lb.toNat
          rw [hspN, ← hsplb]; omega
        · rw [hrun, if_pos hnl, segArgs_nested W K n x g hfire]
          rfl
  · rename_i heq _ hz hbr
    have hnl : nlev g = uL.length := by
      have := congrArg BitVec.toNat heq; rw [h12] at this; rw [this]; exact h23
    have hnest : ∀ lvls pins, g.rl.fire ≠ .nested lvls pins := by
      intro lvls pins hp; have := hfz.mp (h17 ▸ hz); rw [this] at hp; cases hp
    refine deq_plain_exit W K n x R ra t g uL s _ _ ((g.fr.set 20 (g.fr.getD 3 0#64)).getD 13 0#64) hc hsplb hnl hrun hnest ?_ rfl rfl rfl rfl rfl hdf hkept ?_
    · rw [show (g.fr.set 20 (g.fr.getD 3 0#64)).getD 13 0#64 = g.fr.getD 13 0#64 from slot_set_ne (by omega), hs13]
      rw [show (g.fr.set 20 (g.fr.getD 3 0#64)).getD 6 0#64 = g.fr.getD 6 0#64 from slot_set_ne (by omega),
        show (g.fr.set 20 (g.fr.getD 3 0#64)).getD 13 0#64 = g.fr.getD 13 0#64 from slot_set_ne (by omega)] at hbr
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_add, hs6, hs13,
        BitVec.toNat_ofNat] at hbr
      omega
    · simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
      rw [hKC, ← hbp, ← hB, ← h18']
      xent
  · rename_i heq _ hz hbr
    have hnl : nlev g = uL.length := by
      have := congrArg BitVec.toNat heq; rw [h12] at this; rw [this]; exact h23
    have hnest : ∀ lvls pins, g.rl.fire ≠ .nested lvls pins := by
      intro lvls pins hp; have := hfz.mp (h17 ▸ hz); rw [this] at hp; cases hp
    refine deq_plain_exit W K n x R ra t g uL s _ _ ((g.fr.set 20 (g.fr.getD 3 0#64)).getD 6 0#64 + 1#64) hc hsplb hnl hrun hnest ?_ rfl rfl rfl rfl rfl hdf hkept ?_
    · rw [show (g.fr.set 20 (g.fr.getD 3 0#64)).getD 6 0#64 = g.fr.getD 6 0#64 from slot_set_ne (by omega)]
      rw [show (g.fr.set 20 (g.fr.getD 3 0#64)).getD 6 0#64 = g.fr.getD 6 0#64 from slot_set_ne (by omega),
        show (g.fr.set 20 (g.fr.getD 3 0#64)).getD 13 0#64 = g.fr.getD 13 0#64 from slot_set_ne (by omega)] at hbr
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, hs6, hs13, BitVec.toNat_ofNat] at hbr
      simp only [BitVec.toNat_add, hs6, BitVec.toNat_ofNat]
      omega
    · simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
      rw [hKC, ← hbp, ← hB, ← h18']
      xent

end LeqR

end ConLecheX86.F2.Prove.F7.IotaRec.RC
