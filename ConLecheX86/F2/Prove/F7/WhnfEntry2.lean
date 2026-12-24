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

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (probeW : EnvV → Bool → Handle → RM (Option Handle))
    (putW : EnvV → Bool → BitVec 64 → Handle → Handle → RM Unit)
    (run : EnvV → Bool → KnotH → Nat → Handle → RM (Option (Handle × Bool)))
    (hK : ∀ fe f e d i, (K fe (f + 1) e).whnf d i =
      ConLecheX86.Prove.F7.Whnf.slotW (probeW fe e) (putW fe e) (bodyR (run fe e (K fe f e) d) (K fe f e) fe d) i)
    (n : Nat) (y : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K probeW (fun fe e => putW fe e y.σ.hm.w.deepSeen) n y R ra t).Region ((whnfC V K n).Outcome 0 y R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hlive⟩, hrep, hn, htop, hlo, hneed⟩,
    ⟨hacc, hxacc, harea⟩, hrs⟩ := hpre
  have hok := hrep.1
  obtain ⟨hi0, hi3, hlen, hi, hi32⟩ := live_facts hok hlive
  obtain ⟨ev, hv⟩ := Option.isSome_iff_exists.1 hlive
  have htop' : y.φ < 2 ^ 64 := by unfold fuelTop at htop; lia
  refine wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ y.lim) ∗
    ((s.regs.r14.toBitVec + 64#64) ↦₆₄ BitVec.ofNat 64 y.φ) ∗ (KCells V y.S y.B y.x ∗
      TowerCell y.S y.e ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R) ?_ ?_
  · simp only [whnfC, rmC, KnotWords, LimitCell, FuelCell, h14]
    xent
  have hS : WrOK s.regs.r14.toBitVec 4096 := h14 ▸ hacc.1.1
  have hB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := h15 ▸ hacc.1.2.1
  have hdil : s.regs.rdi.toBitVec.toNat < y.x.img.us.length := by lia
  have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  have h56 : y.S + 56#64 = s.regs.r14.toBitVec + 56#64 := by rw [h14]
  have h64 : y.S + 64#64 = s.regs.r14.toBitVec + 64#64 := by rw [h14]
  refine wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ y.lim) ∗
    ((s.regs.r14.toBitVec + 64#64) ↦₆₄ BitVec.ofNat 64 y.φ) ∗
    X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec y.x.img.us ∗
    KRest V y.S y.B y.x ∗ TowerCell y.S y.e ∗
    memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ R) ?_ ?_
  · rw [KCells_eq_at V _ h15, hrt]
    xent
  xrun hk
  all_goals first
    | (xend
       exact rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
         (end_any hm (by xent)))
    | skip
  all_goals first
    | (have hf : (BitVec.ofNat 64 y.φ).ult 1#64 = false := by assumption
       have hφ1 := fuel_pos hf htop'
       rename_i htg
       rw [hdi] at htg
       have he := easy_of_tag hok.arena hv htg (by simp)
       obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by lia⟩
       xend
       refine rmC.out_ret V y.a.i y.σ y.x (y.φ - 1) ?_ hdf hsaved hkept
         ⟨?_, ⟨zext32 hdi hi32, hlive⟩, hrep, KGeom.refl _, Store.Ext.refl _, by lia, fun _ _ _ => rfl⟩ ?_
       · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
         rw [hrt]
       · show (K y.fe (f + 1) y.e).whnf y.a.d y.a.i y.σ = _
         rw [hK]; exact ConLecheX86.Prove.F7.Whnf.slotW_easy he
       · refine SepProp.Satisfies.mono (ret_cell (v := ra.toBitVec) ?_) hm
         rw [hrt, KCells_eq_at V _ h15]
         simp only [KnotWords, LimitCell, FuelCell]
         rw [h56, h64, ← fuel_sub1 hφ1 htop']
         xent)
    | skip
  all_goals
    have hf : (BitVec.ofNat 64 y.φ).ult 1#64 = false := by assumption
    have hne : y.σ.store.isWhnfEasy y.a.i = false := by
      first
      | (rename_i h7 h3 h2 h9 h10
         rw [hdi] at h7 h3 h2 h9 h10
         exact noteasy_of_tag hok.arena hv h7 h3 h2 h9 h10)
      | (rename_i h3 h4 h6
         rw [hdi] at h4 h6
         exact noteasy_of_range hok.arena hv h4 h6)
    have hφ1 := fuel_pos hf htop'
    xcut .full
    · exact ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hlive⟩, hrep, hn, htop, hlo, hneed⟩,
        ⟨hacc, hxacc, harea⟩, hrs, hφ1, hne⟩
    · simp only [KnotWords, LimitCell, FuelCell]
      rw [hrt, KCells_eq_at V _ h15, h56, h64, ← fuel_sub1 hφ1 htop']
      xsep hm

set_option maxHeartbeats 4000000 in
theorem r_full {k : Nat} (hk : XInfixAt code k) (probeW : EnvV → Bool → Handle → RM (Option Handle))
    (putW : EnvV → Bool → BitVec 64 → Handle → Handle → RM Unit)
    (run : EnvV → Bool → KnotH → Nat → Handle → RM (Option (Handle × Bool)))
    (hK : ∀ fe f e d i, (K fe (f + 1) e).whnf d i =
      ConLecheX86.Prove.F7.Whnf.slotW (probeW fe e) (putW fe e) (bodyR (run fe e (K fe f e) d) (K fe f e) fe d) i)
    (hasks : AsksView V) (hcnt : ∀ fe e i σ r σ', probeW fe e i σ = .ok (r, σ') → σ'.hm.w.deepSeen = σ.hm.w.deepSeen)
    {ng nw : Nat} (hng : ng + 48 ≤ cStackSlack) (hnw : nw + 48 ≤ cStackSlack)
    (hget : (getC V probeW ng).Meets 0 (Kraken.Labels.label! "kr_x_get"))
    (hrun : ∀ f, KnotBelow V K (f + 1) → (runC V (fun fe e => run fe e (K fe f e)) nw f).Meets 0 (Kraken.Labels.label! "wm_run"))
    (n : Nat) (hbelow : KnotBelow V K n) (y : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K probeW (fun fe e => putW fe e y.σ.hm.w.deepSeen) n y R ra t).Region ((whnfC V K n).Outcome 0 y R ra t) .full := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hlive⟩, hrep, hn, htop, hlo, -⟩,
    ⟨hacc, -, harea⟩, hrs, hφ1, hne⟩ := hpre
  have hok := hrep.1
  obtain ⟨hi0, hi3, hlen, hi, hi32⟩ := live_facts hok hlive
  have htop' : y.φ < 2 ^ 64 := by unfold fuelTop at htop; lia
  refine wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ y.lim) ∗
    ((s.regs.r14.toBitVec + 64#64) ↦₆₄ BitVec.ofNat 64 (y.φ - 1)) ∗ (KCells V y.S y.B y.x ∗
      TowerCell y.S y.e ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R) ?_ ?_
  · simp only [KnotWords, LimitCell, FuelCell, h14]
    xent
  have hS : WrOK s.regs.r14.toBitVec 4096 := h14 ▸ hacc.1.1
  have hB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := h15 ▸ hacc.1.2.1
  have hdil : s.regs.rdi.toBitVec.toNat < y.x.img.us.length := by lia
  xstep 3
  ·
    xend
    exact rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (end_any hm (by xent))
  rename_i hg
  have hg' : y.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
    simpa [BitVec.ult] using hg
  have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  obtain ⟨hsr, hsw⟩ : StackAt 40 s.regs.rsp.toBitVec := harea.guard (by unfold cStackSlack at hlo; lia)
  have hlo' : y.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
  have h56 : y.S + 56#64 = s.regs.r14.toBitVec + 56#64 := by rw [h14]
  have h64 : y.S + 64#64 = s.regs.r14.toBitVec + 64#64 := by rw [h14]
  obtain ⟨Q0, hQ0⟩ := hasks.cell y.S y.B hrep
  rw [← h14] at hQ0
  refine wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ y.lim) ∗
    ((s.regs.r14.toBitVec + 64#64) ↦₆₄ BitVec.ofNat 64 (y.φ - 1)) ∗
    (((s.regs.r14.toBitVec + 3768#64) ↦₆₄ y.σ.hm.w.deepSeen) ∗ Q0) ∗ TowerCell y.S y.e ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 40) 40 ∗
    memRegion y.lo ((s.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat) ∗ R) ?_ ?_
  · rw [← h14, hQ0, hrt, area_split40 (r := s.regs.rsp.toBitVec) hlo']
    xent
  xrun hk
  obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by lia⟩
  have h40 : (s.regs.rsp.toBitVec - 40#64).toNat = s.regs.rsp.toBitVec.toNat - 40 := sub40_toNat (by lia)
  wcallK2 hget with (⟨y.S, y.B, y.fe, y.x, y.σ, y.φ - 1, y.e, y.lo, y.lim, y.a.i⟩ : KArgs V Handle)
    (frame := F1)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell]
    rw [h56, h64, ← h14, hQ0]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨hdi, rfl, hlive⟩
  case hrep => exact hrep
  case hn => show y.φ - 1 ≤ fuelTop; lia
  case htop => show y.φ - 1 ≤ fuelTop; lia
  case hlo => exact hlo
  case hneed => show y.lo.toNat + ng + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat; unfold cStackSlack at hlo hng; lia
  case hacc => exact hacc
  case hxacc => trivial
  case harea =>
    have := harea.below (n := 48) (by unfold cStackSlack at hlo; lia)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; lia
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept (end_any hm' (by xent))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1' hext1_pk
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    have hφ1'' : φ1 ≤ y.φ - 1 := hφ1'
    have hcnt1 : σ1.hm.w.deepSeen = y.σ.hm.w.deepSeen := hcnt _ _ _ _ _ _ hm1
    have hsp40 : 40 ≤ s.regs.rsp.toBitVec.toNat := by lia
    have hacc1 : KAcc V y.S y.B x1 := hacc.of_geom hgeo1
    have hB1 : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := h15 ▸ hacc1.1.2.1
    have hlive1 := hlive.ext hext1
    obtain ⟨-, -, -, hi1, -⟩ := live_facts hrep1.1 hlive1
    have hbxi := zext32 hdi hi32
    have hbx1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat < x1.img.us.length := by rw [hbxi]; lia
    have hmark := hbx1
    rw [KCells_eq_at V x1 h15]
    xrun hk
    ·
      have hz : BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 := by assumption
      have hc : BitVec.setWidth 16 (x1.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat 0#32 >>> 16) = 0#16 := by assumption
      rw [hbxi] at hc
      have hcl : σ1.store.lbr y.a.i = 0 := (lbr_test hrep1.1 hlive1).mp hc
      have hmiss : v1 = none := by
        cases v1 with
        | none => rfl
        | some r =>
          obtain ⟨hr1, hr2⟩ := hres1
          obtain ⟨hr0, -, -, -, hr32⟩ := live_facts hrep1.1 hr2
          exact absurd (low32_eq0 hr1 hr32 hz) hr0
      subst hmiss
      wcallK2 (hrun f hbelow) with (⟨y.S, y.B, y.fe, x1, σ1, φ1, y.e, y.lo, y.lim, ⟨y.a.i, y.a.d⟩⟩ : KArgs V WR) (frame := F2)
      case hmem =>
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [KCells_eq_at V x1 h15, h56, h64]
        xent
      case h14 => exact h14
      case h15 => exact h15
      case hregs => exact ⟨(by first | exact zext32 hdi hi32 | exact zext32 hbxi hi32), hsi, (by first | rfl | decide), hlive1, hcl⟩
      case hrep => exact hrep1
      case hn => show φ1 ≤ f; lia
      case htop => show φ1 ≤ fuelTop; lia
      case hlo => exact hlo
      case hneed => show y.lo.toNat + nw + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat; unfold cStackSlack at hlo hnw; lia
      case hacc => exact hacc1
      case hxacc => trivial
      case harea =>
        have := harea.below (n := 48) (by unfold cStackSlack at hlo; lia)
        rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
      case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; lia
      case hdf => rfl
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept (end_any hm' (by xent))))
      case hret =>
        intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2' hext2_pk
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
        have hφ2'' : φ2 ≤ φ1 := hφ2'
        xrun hk
        all_goals first
        |
          have hz2 : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
          cases v2 with
          | some r =>
            obtain ⟨hr1, hr2⟩ := hres2
            obtain ⟨hr0, -, -, -, hr32⟩ := live_facts hrep2.1 hr2
            exact absurd (low32_eq0 hr1 hr32 hz2) hr0
          | none =>
          xcut (.loop f σ2 x2 φ2 ConLecheX86.Link.RoundBudget.ownRounds y.a.i)
          · refine ⟨by rw [hrt], rfl, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, zext32 hdi hi32, hsi,
              (by first | exact zext32 hdi hi32 | exact zext32 hbxi hi32), ?_, ?_, by rw [hrt]; exact hal, by rw [hrt]; lia, by rw [hrt]; exact harea,
              hlo, htop, rfl, ?_, hrep2, hgeo1.trans hgeo2, hext1.trans hext2, by lia, ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk,
              by rw [← ConLecheX86.Prove.F7.Whnf.ownRounds_two]; lia, hlive1.ext hext2, hlive1.ext hext2, hacc1.of_geom hgeo2, by lia⟩
            · rw [← hsaved.2.2.2.2.1]; exact h14
            · rw [← hsaved.2.2.2.2.2]; exact h15
            · rw [hK, ConLecheX86.Prove.F7.Whnf.slotW_miss hm1, hcnt1]; exact slot_noroom hne hm1 hcl hm2
          · simp only [FrameW, KnotWords, LimitCell, FuelCell, TowerCell]
            rw [hrt, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
            xsep hm
          · show 3 * φ2 + 1 < 2 ^ 64; unfold fuelTop at htop; lia
        |
          have hz2 : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
          rcases v2 with _ | ⟨r, b⟩
          · exact absurd (low32_ne0 hres2 hz2) id
          obtain ⟨hr1, hr2⟩ := hres2
          xcut (.put σ2 x2 φ2 r)
          · refine ⟨by rw [hrt], rfl, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, zext32 hdi hi32, hr1, ?_, ?_, by rw [hrt]; exact hal, by rw [hrt]; lia,
              by rw [hrt]; exact harea, hlo, htop, ?_, hrep2, hgeo1.trans hgeo2, hext1.trans hext2, by lia,
              ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk, hr2, hlive1.ext hext2, hacc1.of_geom hgeo2⟩
            · rw [← hsaved.2.2.2.2.1]; exact h14
            · rw [← hsaved.2.2.2.2.2]; exact h15
            · rw [hK, ConLecheX86.Prove.F7.Whnf.slotW_miss hm1, hcnt1]; exact slot_run hne hm1 hcl hm2
          · simp only [FrameW, KnotWords, LimitCell, FuelCell, TowerCell]
            rw [hrt, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
            xsep hm
    ·
      have hz : (BitVec.setWidth 32 s1.regs.rax.toBitVec == 0#32) = false := by assumption
      cases v1 with
      | none => exact absurd (low32_ne0 hres1 hz) id
      | some r =>
      obtain ⟨hr1, hr2⟩ := hres1
      xend
      refine rmC.out_ret V r σ1 x1 φ1 ?_ rfl hsaved hkept
        ⟨?_, ⟨hr1, hr2⟩, hrep1, hgeo1, hext1, by lia, hext1_pk⟩ ?_
      · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
        rw [hrt]
      · show (K y.fe (f + 1) y.e).whnf y.a.d y.a.i y.σ = _
        rw [hK]; exact ConLecheX86.Prove.F7.Whnf.slotW_hit hne hm1
      · rw [hrt]
        refine ret_memW (c := y.σ.hm.w.deepSeen) (ra := ra.toBitVec) (v1 := s.regs.rbx.toBitVec) (v2 := s.regs.rbp.toBitVec)
          (v3 := s.regs.r12.toBitVec) (v4 := s.regs.r13.toBitVec)
          (A := KCells V y.S y.B x1) (B := KnotWords y.S y.lim φ1 y.e)
          (C := { regs := HD.regs, res := resH : KSig HD Handle }.xcells y.a) hlo' (SepProp.Satisfies.mono ?_ hm)
        simp only [KnotWords, LimitCell, FuelCell, TowerCell]
        rw [KCells_eq_at V x1 h15]
        xent
    ·
      have hz : BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 := by assumption
      have hc : (BitVec.setWidth 16 (x1.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat 0#32 >>> 16) == 0#16) = false := by assumption
      rw [hbxi] at hc
      have hop : σ1.store.lbr y.a.i ≠ 0 := fun h0 => by
        rw [(lbr_test hrep1.1 hlive1).mpr h0] at hc; exact absurd hc (by decide)
      cases v1 with
      | some r =>
        obtain ⟨hr1, hr2⟩ := hres1
        obtain ⟨hr0, -, -, -, hr32⟩ := live_facts hrep1.1 hr2
        exact absurd (low32_eq0 hr1 hr32 hz) hr0
      | none =>
      xcut (.loop f σ1 x1 φ1 ConLecheX86.Link.RoundBudget.ownRounds y.a.i)
      · refine ⟨by rw [hrt], rfl, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, zext32 hdi hi32, hsi,
          zext32 hdi hi32, ?_, ?_, by rw [hrt]; exact hal, by rw [hrt]; lia, by rw [hrt]; exact harea,
          hlo, htop, rfl, ?_, hrep1, hgeo1, hext1, by lia, hext1_pk, by rw [← ConLecheX86.Prove.F7.Whnf.ownRounds_two]; lia,
          hlive.ext hext1, hlive.ext hext1, hacc.of_geom hgeo1, by lia⟩
        · rw [← hsaved.2.2.2.2.1]; exact h14
        · rw [← hsaved.2.2.2.2.2]; exact h15
        · rw [hK, ConLecheX86.Prove.F7.Whnf.slotW_miss hm1, hcnt1]; exact slot_open hne hm1 hop
      · simp only [FrameW, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [KCells_eq_at V x1 h15, hrt, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
        xsep hm
      · show 3 * φ1 + 1 < 2 ^ 64; unfold fuelTop at htop; lia

theorem r_put {k : Nat} (hk : XInfixAt code k) (probeW : EnvV → Bool → Handle → RM (Option Handle))
    (putW : EnvV → Bool → BitVec 64 → Handle → Handle → RM Unit) {np : Nat} (hnp : np + 48 ≤ cStackSlack)
    (hput : (putWC V putW np).Meets 0 (Kraken.Labels.label! "kr_x_put_w"))
    (n : Nat) (y : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) (σp : RState) (xp : KImg V)
    (φp v : Nat) :
    (cuts V K probeW (fun fe e => putW fe e y.σ.hm.w.deepSeen) n y R ra t).Region ((whnfC V K n).Outcome 0 y R ra t) (.put σp xp φp v) := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, hax, hS14, hB15, hal, hlo1, harea, hlo, htop, hmod, hrep, hgeo, hext,
    hφ, hext_pk, hv, hi, hacc⟩ := hpre
  have hb := t_of_s hsp
  have ht40 : 40 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; lia
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by rw [hsp]; exact sub40_toNat ht40
  obtain ⟨-, -, -, -, hv32⟩ := live_facts hrep.1 hv
  obtain ⟨-, -, -, -, hi32⟩ := live_facts hrep.1 hi
  refine wpS_ent (P' := FrameSW ra t y.σ.hm.w.deepSeen s.regs.rsp.toBitVec ∗ ((KCells V y.S y.B xp ∗ KnotWords y.S y.lim φp y.e ∗
      memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)) ?_ ?_
  · rw [frameW_rel hb, ← hsp]
    exact SepProp.entails_refl _
  simp only [FrameSW]
  obtain ⟨hsr, hsw⟩ : StackAt 40 t.regs.rsp.toBitVec := harea.guard (by unfold cStackSlack at hlo1; lia)
  rw [hb] at hsr hsw
  xrun hk
  wcallK2 hput with (⟨y.S, y.B, y.fe, xp, σp, φp, y.e, y.lo, y.lim, ⟨y.a.i, v, y.σ.hm.w.deepSeen⟩⟩ : KArgs V HVC) (frame := F1)
  case hmem =>
    simp only [KAt]
    xent
  case h14 => rw [h14]; exact hS14
  case h15 => rw [h15]; exact hB15
  case hregs => exact ⟨zext32 hbx hi32, zext32 hax hv32, rfl, hi, hv⟩
  case hrep => exact hrep
  case hn => show φp ≤ fuelTop; lia
  case htop => show φp ≤ fuelTop; lia
  case hlo => exact hlo
  case hneed => show y.lo.toNat + np + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlo1 hnp; lia
  case hacc => exact hacc
  case hxacc => trivial
  case harea =>
    have := harea.below (n := 48) (by unfold cStackSlack at hlo1; lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of V hg' h14 h15 hkept (end_any hm' (by xent))))
  case hret =>
    intro s1 u σ1 x1 φ1 hm1 _ hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [KAt]
    xrun hk
    xend
    refine rmC.out_ret V v σ1 x1 φ1 ?_ rfl ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨hmod.trans (putRet_run hm1), ⟨zext32 hax hv32, hv.ext hext1⟩, hrep1, hgeo.trans hgeo1,
        hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)⟩ ?_
    · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
      rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · rw [hb]
      refine ret_memW_b (c := y.σ.hm.w.deepSeen) (ra := ra.toBitVec) (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec)
        (v3 := t.regs.r12.toBitVec) (v4 := t.regs.r13.toBitVec)
        (A := KCells V y.S y.B x1) (B := KnotWords y.S y.lim φ1 y.e)
        (C := { regs := HD.regs, res := resH : KSig HD Handle }.xcells y.a) (by rw [← hb]; unfold cStackSlack at hlo1; lia)
        (by lia) (SepProp.Satisfies.mono ?_ hm)
      xent

end ConLecheX86.F2.Prove.F7.Whnf
