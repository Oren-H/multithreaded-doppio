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
theorem r_leq {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (hle : (lvlEquivC (ConLecheX86.F2.Prove.F7.KView.withEnv W) n).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (i : Nat) (uL : List Handle) :
    (cutsC W K n x R ra t).Region (Post W K n x R ra t) (.leq g i uL) := by
  xenter hk
  obtain ⟨⟨hin, hfrb, hmb, hmb2, hmn, hlim, h18, h19, hlvs, hhs, hlv, hus, husl, hlb, h12⟩, hsplb, hrbx, hr13,
    h23, huL, hiN, hiU, hrun⟩ := hpre
  obtain ⟨harea, hfw, hB, hS, hwB, hacc, hxacc, hregs, hslack, hlimt, hfb⟩ := inpre_facts W K n x t hin
  have hin0 := hin
  obtain ⟨hT, hbp, hsp, h14, h15, hdf, hkept, hal, hlo, hsf, hrep, hgeo, hext, hφ, hext_pk, hfr, hfe, hra⟩ := hin0
  obtain ⟨hlsp, htopw, huL32, -, hw1u, hcells⟩ := ls_facts hrep.1 huL
  have hra' : ConLecheX86.Prove.F7.IotaRec.RecArea g.xc.env x.a.base g.aws g.alim := by rw [hgeo.2.2.1]; exact hra.1
  obtain ⟨Rst, hKC⟩ := kcells_open W (S := x.S) (B := x.B) hra'
  have h18' : g.fr.getD 18 0#64 = g.lb := h18
  have hmbf := hmb.2.2.2.2.2.2.2.2.2.2.2
  have hlbw : WrOK g.lb (4 * g.lvs.length) := by
    have e1 : 4 * g.lvs.length ≤ ConLecheX86.Prove.F7.IotaRec.rnd16 g.lvs.length := by unfold ConLecheX86.Prove.F7.IotaRec.rnd16; omega
    have e2 : x.lo.toNat ≤ g.lb.toNat := by rw [← hsplb]; exact hlo
    refine ConLecheX86.Prove.F7.IotaRec.RC.stack_wr harea e2 ?_
    omega
  rw [← h18'] at hlbw
  simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
  rw [hKC, ← hbp, ← hB, ← h18']
  have hcl : g.cmpLvls.length = nlev g := by rw [← hhs, ← hlvs]; simp only [hs, List.length_map]
  xstep 6
  ·
    rename_i hbr
    have hiN' : i = nlev g := by rw [← hrbx, ← h12, hbr]
    xcut (.leqend g uL)
    · refine ⟨⟨hin, hfrb, hmb, hmb2, hmn, hlim, h18, h19, hlvs, hhs, hlv, hus, husl, hlb, h12⟩, hsplb, h23, huL, ?_⟩
      rw [hrun]
      exact leq_end_run hcl (by omega) rfl
    · simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
      rw [hKC, ← hbp, ← hB, ← h18']
      xsep hm
    · omega
  ·
    rename_i hb1 hb2
    have hiU' : i = uL.length := by
      have := congrArg BitVec.toNat hb2
      rw [hrbx] at this; rw [this]; exact h23
    xcut (.leqend g uL)
    · refine ⟨⟨hin, hfrb, hmb, hmb2, hmn, hlim, h18, h19, hlvs, hhs, hlv, hus, husl, hlb, h12⟩, hsplb, h23, huL, ?_⟩
      rw [hrun]
      exact leq_end_run hcl (by omega) rfl
    · simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
      rw [hKC, ← hbp, ← hB, ← h18']
      xsep hm
    · omega
  · rename_i hb1 hb2
    have hiN2 : i < nlev g := by
      rcases Nat.lt_or_eq_of_le hiN with h | h
      · exact h
      · exfalso; revert hb1; simp only [beq_eq_false_iff_ne, ne_eq, Decidable.not_not]
        intro hne; apply hne; apply BitVec.eq_of_toNat_eq; rw [hrbx, h12, h]
    have hiU2 : i < uL.length := by
      rcases Nat.lt_or_eq_of_le hiU with h | h
      · exact h
      · exfalso; revert hb2; simp only [beq_eq_false_iff_ne, ne_eq, Decidable.not_not]
        intro hne; apply hne; apply BitVec.eq_of_toNat_eq; rw [hrbx, h]; exact h23.symm
    obtain ⟨A, hA⟩ : ∃ A, s.regs.r15.toBitVec + s.regs.r13.toBitVec * 4#64 + 16#64 = A := ⟨_, rfl⟩
    rw [hA]
    have he1 : A + s.regs.rbx.toBitVec * 4#64 = s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (g.usj + 4 + i)) := by
      rw [← hA]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hr13, hrbx]
      omega
    have hwsl : g.xc.img.us.length ≤ 2 ^ 32 := by rw [hrep.1.arena.len]; exact hrep.1.wf.cap_le
    have hrd1 : RdOK (A + s.regs.rbx.toBitVec * 4#64) 4 :=
      rdokC_unit hwB he1 (by omega) (by omega)
    refine wpS_rd (rdC_unit (by xent) he1 (by omega)) (fun hr1 => ?_)
    xrun hk
    have hli : i < g.lvs.length := by omega
    have hcli : i < g.cmpLvls.length := by omega
    have hdi : (BitVec.setWidth 64 (g.xc.img.us.getD (g.usj + 4 + i) 0#32)).toNat = uL[i] := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
      exact hcells i hiU2
    have hcmp : g.cmpLvls[i]'hcli = (g.lvs[i]'hli).toNat := by simp only [← hhs, hs, List.getElem_map]
    have hsi : (BitVec.setWidth 64 (g.lvs.getD (BitVec.toNat (s.regs.rbx.toBitVec * 4#64) / 4) 0#32)).toNat =
        g.cmpLvls[i]'hcli := by
      have e4 : BitVec.toNat (s.regs.rbx.toBitVec * 4#64) / 4 = i := by
        rw [BitVec.toNat_mul, hrbx]; simp only [BitVec.toNat_ofNat]; omega
      rw [e4, BitVec.toNat_setWidth, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hli, Option.getD_some, hcmp]
      exact Nat.mod_eq_of_lt (by have := (g.lvs[i]'hli).isLt; omega)
    have hdu : (g.σc.store.decodeL (uL[i]'hiU2)).isSome := ConLecheX86.Prove.F7.IotaRec.RC.ls_decode hrep.1.wf huL _ (List.getElem_mem hiU2)
    have hdv : (g.σc.store.decodeL (g.cmpLvls[i]'hcli)).isSome := by
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hlv _ (List.getElem_mem hcli))
      exact ConLecheX86.Link.decodeL_isSome_of_view hrep.1.wf hv
    obtain ⟨_, _, ⟨⟨_, _, _, _, hφn, hφtop, _, _⟩, _⟩, _, _⟩ := id hT
    have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
      have h1 := harea.below (n := t.regs.rsp.toBitVec.toNat - g.sp.toNat + 8)
        (by unfold cStackSlack at hslack; omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (t.regs.rsp.toBitVec.toNat - g.sp.toNat + 8) =
        s.regs.rsp.toBitVec - 8#64 by
          rw [hsp]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := g.sp.isLt; unfold cStackSlack at hslack
          omega] at h1
    xcallK2 hle with
      (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x g.xc g.σc g.φc (⟨uL[i]'hiU2, g.cmpLvls[i]'hcli⟩ : UV)) (frame := F1)
    case F1 => exact BufCells x.a.buf x.a.vs ∗ ((ConLecheX86.Prove.F7.IotaRec.Buf g.lb g.lvs ∗ ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs) ∗ Frame t g.fr ∗ Saved t ra ∗ R)
    case hmem =>
      simp only [KAt, ConLecheX86.Prove.F7.IotaRec.Buf, Frame, BufCells]
      rw [hKC, ← hbp, ← hB, ← h18', hsp]
      xent
    case h14 => exact hS
    case h15 => exact hB
    case hregs =>
      refine ⟨hdi, hsi, hdu, hdv, ?_, ?_⟩
      · show uL[i]'hiU2 < 2 ^ 32
        rw [← hdi, BitVec.toNat_setWidth]
        exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _)
      · show g.cmpLvls[i]'hcli < 2 ^ 32
        rw [hcmp]; exact (g.lvs[i]'hli).isLt
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφn
    case htop => exact Nat.le_trans hφ hφtop
    case hlo => exact hslack
    case hneed =>
      show x.lo.toNat + 48 + 8 ≤ s.regs.rsp.toBitVec.toNat
      rw [hsp]; unfold cStackSlack at hslack; omega
    case hacc => exact hacc
    case hxacc => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; exact hal
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl ?_)
      unfold Post iotaRecC; rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
      exact ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (any_absorb (any_absorb (any_absorb (any_absorb hm'))))
    case hret =>
      intro s1 v1 σ2 x2 φ2 hm1 hres1 hrep2 hgeo2 hext2 hφ2 hext2_pk
      have hrax : s1.regs.rax.toBitVec.toNat = obCode v1 := hres1
      have hX2 : g.σc.store.Ext σ2.store := hext2
      have hX2_pk := hext2_pk
      have hG2 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x x2 := hgeo.trans hgeo2
      have hXX : x.σ.store.Ext σ2.store := hext.trans hext2
      have hXX_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext2 hext_pk hext2_pk)
      have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hφ
      have hin2 : InPre W K n x t { g with xc := x2, σc := σ2, φc := φ2 } (afterCall s s1) :=
        ⟨hT, hbp, hsp, h14, h15, rfl, hkept, hal, hlo, hsf, hrep2, hG2, hXX, hΦ2, hXX_pk, hfr, hfe, hra⟩
      xrun hk
      ·
        xend
        unfold Post iotaRecC; rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
        exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.decline h14 h15 (by first | rfl | exact hdf) hkept
          (ConLecheX86.Prove.F7.IotaRec.RC.end_any hm (by simp only [KAt, Saved]; xent))
      ·
        rename_i hb2 _ hb0
        have hv := ConLecheX86.Prove.F7.IotaRec.RC.ob_false hrax hb0
        subst hv
        xcut (.none { g with xc := x2, σc := σ2, φc := φ2 })
        · refine ⟨hin2, ?_⟩
          rw [hrun, RM.bind_ok (leqR_false hiU2 hcli hm1)]
          rfl
        · rw [hsp] at hm
          have hAB : ConLecheX86.Prove.F7.IotaRec.Buf g.lb g.lvs ∗ ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs ⊢ memRegion g.sp ((fb t).toNat - g.sp.toNat) := by
            rw [hsplb]; exact bufs_region hlb hmbf (by have := (fb t).isLt; omega)
          exact SepProp.Satisfies.mono (kat_inmem W x R ra t _ { g with xc := x2, σc := σ2, φc := φ2 }
            rfl rfl rfl rfl rfl hAB) hm
        · omega
      ·
        rename_i hb2 _ hb0
        have hv := ConLecheX86.Prove.F7.IotaRec.RC.ob_true hrax hb2 hb0
        subst hv
        xcut (.leq { g with xc := x2, σc := σ2, φc := φ2 } (i + 1) uL)
        · refine ⟨⟨hin2, hfrb, ?_, hmb2, hmn, hlim, h18, h19, hlvs, hhs, ?_, hX2.viewLs? hus, husl, hlb, h12⟩,
            hsplb, ?_, hr13, h23, hX2.viewLs? huL, hiN2, hiU2, ?_⟩
          · obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := hmb
            exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11.trans hX2, c12⟩
          · intro v hv
            obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hlv v hv)
            rw [hX2.viewL? hw]; rfl
          · show (s.regs.rbx.toBitVec + 1#64).toNat = i + 1
            rw [BitVec.toNat_add, hrbx]; simp only [BitVec.toNat_ofNat]; omega
          · rw [hrun]
            exact ConLecheX86.Prove.F7.IotaRec.RC.bind_congr_run (leqR_true hiU2 hcli hm1)
        · rw [hsp] at hm
          exact SepProp.Satisfies.mono (kat_inmem W x R ra t _ { g with xc := x2, σc := σ2, φc := φ2 }
            rfl rfl rfl rfl rfl (SepProp.entails_refl _)) hm
        · omega

end LeqR

end ConLecheX86.F2.Prove.F7.IotaRec.RC
