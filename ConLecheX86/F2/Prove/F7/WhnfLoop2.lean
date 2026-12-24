import ConLecheX86.F2.Prove.F7.WhnfCuts2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche

namespace ConLecheX86.F2.Prove.F7.Whnf
open_if_ns ConLecheX86.Prove.F7.Whnf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

open_if_ns ConLecheX86.F2.Prove.F7

variable (V : KView) (K : EnvV → Nat → Bool → KnotH) [XHost]

theorem r_loop {k : Nat} (hk : XInfixAt code k) (probeW : EnvV → Bool → Handle → RM (Option Handle))
    (putW : EnvV → Bool → Handle → Handle → RM Unit)
    (n : Nat) (hbelow : KnotBelow V K n) (y : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (f : Nat) (σc : RState) (xc : KImg V) (φc mf cur : Nat) :
    (cuts V K probeW putW n y R ra t).Region ((whnfC V K n).Outcome 0 y R ra t) (.loop f σc xc φc mf cur) := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, h12, hbp, hS14, hB15, hal, hlo1, harea, hlo, htop, rfl, hmod, hrep,
    hgeo, hext, hφ, hext_pk, hφm, hcur, hi, hacc, hφf⟩ := hpre
  have hb := t_of_s hsp
  have ht40 : 40 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; lia
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by rw [hsp]; exact sub40_toNat ht40
  obtain ⟨hc0, -, -, -, hc32⟩ := live_facts hrep.1 hcur
  have htop' : φc < 2 ^ 64 := by unfold fuelTop at htop; lia
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  have h56 : y.S + 56#64 = s.regs.r14.toBitVec + 56#64 := by rw [hS]
  have h64 : y.S + 64#64 = s.regs.r14.toBitVec + 64#64 := by rw [hS]
  refine wpS_ent (P' := FrameSW ra t y.σ.hm.w.deepSeen s.regs.rsp.toBitVec ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ y.lim) ∗
      ((s.regs.r14.toBitVec + 64#64) ↦₆₄ BitVec.ofNat 64 φc) ∗ (KCells V y.S y.B xc ∗ TowerCell y.S y.e ∗
      memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R) ?_ ?_
  · rw [frameW_rel hb, ← hsp]
    simp only [KnotWords, LimitCell, FuelCell]
    rw [h56, h64]
    xent
  simp only [FrameSW]
  have hSw : WrOK s.regs.r14.toBitVec 4096 := hS ▸ hacc.1.1
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 48) (by unfold cStackSlack at hlo1; lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  xrun hk
  ·
    xend
    exact rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf hkept (end_any hm (by xent))
  have hf : (BitVec.ofNat 64 φc).ult 2#64 = false := by assumption
  have hφ1 := ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.fuel_two hf htop'
  wcallK2 (hbelow f (by lia)).whnfCore with
    (⟨y.S, y.B, y.fe, xc, σc, φc - 2, y.e, y.lo, y.lim, ⟨cur, false, y.a.d⟩⟩ : KArgs V HFD) (frame := F1)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell]
    rw [h56, h64, ← ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.fuel_sub2 hφ1 htop']
    xent
  case h14 => exact hS.symm
  case h15 => exact hB.symm
  case hregs => exact ⟨zext32 hbp hc32, rfl, h12, hcur⟩
  case hrep => exact hrep
  case hn => show φc - 2 ≤ f; lia
  case htop => show φc - 2 ≤ fuelTop; lia
  case hlo => exact hlo
  case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlo1; lia
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of V hg' h14 h15 hkept (end_any hm' (by xent))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1' hext1_pk
    simp only [KAt]
    have hφ1'' : φ1 ≤ φc - 2 := hφ1'
    obtain ⟨hr1, hl1⟩ := hres1
    obtain ⟨mf', rfl⟩ : ∃ mf', mf = mf' + 1 := ⟨mf - 1, by lia⟩
    xrun hk
    xcut (.wc f σc cur mf' σ1 x1 φ1 v1)
    · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, hr1, hS14, hB15, hal, hlo1, harea, hlo,
        htop, rfl, hmod, hm1, hrep1, hgeo.trans hgeo1, hext.trans hext1, by lia,
        (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), by lia, hl1, hi.ext hext1,
        hacc.of_geom hgeo1, by lia⟩
    · rw [frameW_rel hb, ← hsp]
      simp only [FrameSW]
      xsep hm
    · show 3 * φ1 + 3 < 3 * φc + 1; lia

theorem r_rn {k : Nat} (hk : XInfixAt code k) (probeW : EnvV → Bool → Handle → RM (Option Handle))
    (putW : EnvV → Bool → Handle → Handle → RM Unit) {nr : Nat} (hnr : nr + 48 ≤ cStackSlack)
    (hrn : ∀ f, KnotBelow V K (f + 1) → (rnC V K nr f).Meets 0 (Kraken.Labels.label! "reduce_nat"))
    (n : Nat) (hbelow : KnotBelow V K n) (y : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (f : Nat) (σc : RState) (cur mf : Nat) (σ1 : RState) (x1 : KImg V) (φ1 v1 : Nat) :
    (cuts V K probeW putW n y R ra t).Region ((whnfC V K n).Outcome 0 y R ra t) (.rn f σc cur mf σ1 x1 φ1 v1) := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, h12, h13, hS14, hB15, hal, hlo1, harea, hlo, htop, rfl, hmod, hm1,
    hrep1, hgeo1, hext1, hφ, hext1_pk, hφm, hl1, hi, hacc1, hφf⟩ := hpre
  have hb := t_of_s hsp
  have ht40 : 40 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; lia
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by rw [hsp]; exact sub40_toNat ht40
  obtain ⟨hv0, -, -, -, hv32⟩ := live_facts hrep1.1 hl1
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  refine wpS_ent (P' := FrameSW ra t y.σ.hm.w.deepSeen s.regs.rsp.toBitVec ∗ ((KCells V y.S y.B x1 ∗ KnotWords y.S y.lim φ1 y.e ∗
      memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)) ?_ ?_
  · rw [frameW_rel hb, ← hsp]
    exact SepProp.entails_refl _
  simp only [FrameSW]
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 48) (by unfold cStackSlack at hlo1; lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  xrun hk
  wcallK2 (hrn f hbelow) with
    (⟨y.S, y.B, y.fe, x1, σ1, φ1, y.e, y.lo, y.lim, ⟨v1, y.a.d⟩⟩ : KArgs V HD) (frame := F2)
  case hmem =>
    simp only [KAt]
    xent
  case h14 => exact hS.symm
  case h15 => exact hB.symm
  case hregs => exact ⟨zext32 h13 hv32, h12, hl1⟩
  case hrep => exact hrep1
  case hn => show φ1 ≤ f; lia
  case htop => show φ1 ≤ fuelTop; lia
  case hlo => exact hlo
  case hneed => show y.lo.toNat + nr + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlo1 hnr; lia
  case hacc => exact hacc1
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of V hg' h14 h15 hkept (end_any hm' (by xent))))
  case hret =>
    intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
    simp only [KAt]
    have hG2 : KGeom V y.x x2 := hgeo1.trans hgeo2
    have hX2 : y.σ.store.Ext σ2.store := hext1.trans hext2
    have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)
    have hφ2' : φ2 ≤ φ1 := hφ2
    have hacc2 : KAcc V y.S y.B x2 := hacc1.of_geom hgeo2
    xstep 2
    ·
      rename_i hz
      cases v2 with
      | some r2 =>
        obtain ⟨hr2, hl2⟩ := hres2
        obtain ⟨h0, -, -, -, -⟩ := live_facts hrep2.1 hl2
        exact (rax_some hr2 h0 hz).elim
      | none =>
      xcut (.unf f σc cur mf σ1 v1 σ2 x2 φ2)
      · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, h13, hS14, hB15, hal, hlo1, harea, hlo,
          htop, rfl, hmod, hm1, hm2, hrep2, hG2, hX2, by lia, hX2_pk, by lia, hl1.ext hext2, hi.ext hext2,
          hacc2, by lia⟩
      · rw [frameW_rel hb, ← hsp]
        simp only [FrameSW]
        xsep hm
      · show 3 * φ2 + 1 < 3 * φ1 + 2; lia
    ·
      rename_i hz
      cases v2 with
      | none => exact (rax_none hres2 hz).elim
      | some r2 =>
      obtain ⟨hr2, hl2⟩ := hres2
      have hr2' : s2.regs.rax.toBitVec.toNat = r2 := hr2
      obtain ⟨h0, -, -, hr2l, hr232⟩ := live_facts hrep2.1 hl2
      obtain ⟨ev2, hv2⟩ := Option.isSome_iff_exists.1 hl2
      have hB2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := hB ▸ hacc2.1.2.1
      have hr2a : s2.regs.rax.toBitVec.toNat < x2.img.us.length := by lia
      rw [KCells_eq_at V _ hB.symm]
      xrun hk
      ·
        have hlit := lit_of_tag hrep2.1.arena hv2 (by rw [← hr2']; assumption) (Or.inl rfl)
        xcut (.put σ2 x2 φ2 r2)
        · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, hr2', hS14, hB15, hal, hlo1, harea, hlo,
            htop, hmod.trans (tail_lit hm1 hm2 hlit), hrep2, hG2, hX2, by lia, hX2_pk, hl2,
            hi.ext hext2, hacc2⟩
        · rw [frameW_rel hb, ← hsp, KCells_eq_at V _ hB.symm]
          simp only [FrameSW]
          xsep hm
        · show 0 < 3 * φ1 + 2; lia
      ·
        have hlit := lit_of_tag hrep2.1.arena hv2 (by rw [← hr2']; assumption) (Or.inr rfl)
        xcut (.put σ2 x2 φ2 r2)
        · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, hr2', hS14, hB15, hal, hlo1, harea, hlo,
            htop, hmod.trans (tail_lit hm1 hm2 hlit), hrep2, hG2, hX2, by lia, hX2_pk, hl2,
            hi.ext hext2, hacc2⟩
        · rw [frameW_rel hb, ← hsp, KCells_eq_at V _ hB.symm]
          simp only [FrameSW]
          xsep hm
        · show 0 < 3 * φ1 + 2; lia
      ·
        rename_i h9 h10
        rw [hr2'] at h9 h10
        have hnl := notlit_of_tag hrep2.1.arena hv2 h9 h10
        xcut (.loop f σ2 x2 φ2 mf r2)
        · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, zext32 hr2' hr232, hS14, hB15, hal,
            hlo1, harea, hlo, htop, rfl, hmod.trans (tail_nat hm1 hm2 hnl), hrep2, hG2,
            hX2, by lia, hX2_pk, by lia, hl2, hi.ext hext2, hacc2, by lia⟩
        · rw [frameW_rel hb, ← hsp, KCells_eq_at V _ hB.symm]
          simp only [FrameSW]
          xsep hm
        · show 3 * φ2 + 1 < 3 * φ1 + 2; lia

theorem r_unf {k : Nat} (hk : XInfixAt code k) (probeW : EnvV → Bool → Handle → RM (Option Handle))
    (putW : EnvV → Bool → Handle → Handle → RM Unit) {nua : Nat} (hnua : nua + 48 ≤ cStackSlack)
    (hua : ∀ f, KnotBelow V K (f + 1) →
      (ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC V K nua f).Meets 0 (Kraken.Labels.label! "whnf_core_ua"))
    (n : Nat) (hbelow : KnotBelow V K n) (y : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (f : Nat) (σc : RState) (cur mf : Nat) (σ1 : RState) (v1 : Nat) (σ2 : RState) (x2 : KImg V) (φ2 : Nat) :
    (cuts V K probeW putW n y R ra t).Region ((whnfC V K n).Outcome 0 y R ra t)
      (.unf f σc cur mf σ1 v1 σ2 x2 φ2) := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, h12, h13, hS14, hB15, hal, hlo1, harea, hlo, htop, rfl, hmod, hm1, hm2,
    hrep2, hG2, hX2, hφ, hX2_pk, hφm, hl1, hi, hacc2, hφf⟩ := hpre
  have hb := t_of_s hsp
  have ht40 : 40 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; lia
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by rw [hsp]; exact sub40_toNat ht40
  obtain ⟨hv0, -, -, -, hv32⟩ := live_facts hrep2.1 hl1
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  refine wpS_ent (P' := FrameSW ra t y.σ.hm.w.deepSeen s.regs.rsp.toBitVec ∗ ((KCells V y.S y.B x2 ∗ KnotWords y.S y.lim φ2 y.e ∗
      memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)) ?_ ?_
  · rw [frameW_rel hb, ← hsp]
    exact SepProp.entails_refl _
  simp only [FrameSW]
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 48) (by unfold cStackSlack at hlo1; lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  xrun hk
  refine ConLecheX86.Hand.Prove.F7.WhnfUaCall.wpS_callUA _ _ (F := ?F3) (by xtgt) (hua f hbelow)
    (⟨y.S, y.B, y.fe, x2, σ2, φ2, y.e, y.lo, y.lim, ⟨v1, y.a.d⟩⟩ : KArgs V HD) ?hmem
    ?h14 ?h15 ?hregs ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem =>
    simp only [KAt, ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaSig]
    xent
  case h14 => exact hS.symm
  case h15 => exact hB.symm
  case hregs => exact ⟨zext32 h13 hv32, h12, hl1⟩
  case hrep => exact hrep2
  case hn => show φ2 ≤ f; lia
  case htop => show φ2 ≤ fuelTop; lia
  case hlo => exact hlo
  case hneed =>
    show y.lo.toNat + nua + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlo1 hnua; lia
  case hacc => exact hacc2
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of V hg' h14 h15 hkept (end_any hm' (by xent))))
  case hret =>
    intro s3 v3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hstr3 hext3_pk
    simp only [KAt, ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaSig]
    have hG3 : KGeom V y.x x3 := hG2.trans hgeo3
    have hX3 : y.σ.store.Ext σ3.store := hX2.trans hext3
    have hX3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk)
    have hφ3' : φ3 ≤ φ2 := hφ3
    xstep 2
    ·
      rename_i hz3
      cases v3 with
      | none => exact (rax_none hres3 hz3).elim
      | some r3 =>
      obtain ⟨hr3, hl3⟩ := hres3
      obtain ⟨A, σu, hu, hw⟩ := ConLecheX86.Hand.Prove.F7.WhnfUaCall.uaH_some hm3
      have hs3 : φ3 + 2 ≤ φ2 := by
        rcases hstr3 with h | h
        · cases h
        · exact h
      obtain ⟨mf', rfl⟩ : ∃ mf', mf = mf' + 1 := ⟨mf - 1, by lia⟩
      xcut (.wc f σu A mf' σ3 x3 φ3 r3)
      · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, hr3, hS14, hB15, hal, hlo1, harea,
          hlo, htop, rfl, hmod.trans (tail_unfold hm1 hm2 hu), hw, hrep3, hG3, hX3, by lia, hX3_pk, by lia,
          hl3, hi.ext hext3, hacc2.of_geom hgeo3, by lia⟩
      · rw [frameW_rel hb, ← hsp]
        simp only [FrameSW]
        xsep hm
      · show 3 * φ3 + 3 < 3 * φ2 + 1; lia
    ·
      rename_i hz3
      cases v3 with
      | some r3 =>
        obtain ⟨hr3, hl3⟩ := hres3
        obtain ⟨h0, -, -, -, -⟩ := live_facts hrep3.1 hl3
        exact (rax_some hr3 h0 hz3).elim
      | none =>
      have hu := ConLecheX86.Hand.Prove.F7.WhnfUaCall.uaH_none hm3
      xrun hk
      xcut (.put σ3 x3 φ3 v1)
      · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, zext32 h13 hv32, hS14, hB15, hal, hlo1,
          harea, hlo, htop, hmod.trans (tail_stuck hm1 hm2 hu), hrep3, hG3, hX3, by lia, hX3_pk,
          hl1.ext hext3, hi.ext hext3, hacc2.of_geom hgeo3⟩
      · rw [frameW_rel hb, ← hsp]
        simp only [FrameSW]
        xsep hm
      · show 0 < 3 * φ2 + 1; lia

end ConLecheX86.F2.Prove.F7.Whnf
