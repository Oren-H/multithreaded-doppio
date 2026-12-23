import ConLecheX86.F2.Prove.F7.DefeqFrame

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Hand.Prove.F7.DefeqPair (PairKView PairPutI)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.F2.Prove.F7.DefeqC
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Defeq
open_if_ns ConLecheX86.Prove

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 8000000 in
/-- **`defeq__miss`**: the frame; with both keys' `F_NRES` bits clear on to the body, else to the question. -/
theorem r_miss {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.V13.Defeq.code k) (P : PairKView V)
    (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K P n x R ra t).Region ((defeqC V K n).Outcome 0 x R ra t) .miss := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc0, hφ1, hab, hnone, hr8, hrax⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hla, hlb⟩, hrep, hφn, hφt, hlim, -⟩ := id hargs
  obtain ⟨hacc, -, harea⟩ := id hacc0
  have hsl : cStackSlack = 1048576 := rfl
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have hS : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact RdOK.of_wr hacc.1.2.1
  obtain ⟨-, -, -, halt, -⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hrep.1 hla
  obtain ⟨-, -, -, hblt, -⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hrep.1 hlb
  rw [← h14]
  xrun hk
  · xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end V Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (by xanyR hm)
  have hg : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
  have hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
  have h40 : x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have hstat : Stat V n x t := by
    refine ⟨by rw [← hsp]; exact hal, by rw [← hsaved.2.2.2.2.1]; exact h14, by rw [← hsaved.2.2.2.2.2]; exact h15,
      hla, hlb, hrep, hφn, hφt, hlim, hacc, by rw [← hsp]; exact harea, hφ1, by rw [← hsp]; exact hge, hab⟩
  rw [frameM h40]
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by omega)
  simp only [KCells, StoreCells2]
  rw [← h15]
  xrun hk
  · have hga : (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32 == 0#32) = false := by assumption
    rw [hdi, ConLecheX86.F2.Prove.Kept.guard_eq, ConLecheX86.F2.Prove.Kept.nres_eq_resV hrep.1 hla] at hga
    xcut .ask
    · exact ⟨⟨by show s.regs.rsp.toBitVec - 40#64 = _; rw [hsp], hsaved, hdf, hkept⟩, ⟨hdi, hsi, hdx⟩, hstat, hnone,
        by have : x.σ.store.resBit x.a.a = false := by simpa using hga
           rw [this]; rfl⟩
    · simp only [CMem, FTop, FMid, KCells, StoreCells2]
      rw [← hsp, ← h14, ← h15, ← hr8, show setAddr (P.pi x.x.kept) x.a.a x.a.b = s.regs.rax.toBitVec from hrax.symm]
      xsep hm
  · have hgb : (x.x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32 &&& 1024#32 == 0#32) = false := by assumption
    rw [hsi, ConLecheX86.F2.Prove.Kept.guard_eq, ConLecheX86.F2.Prove.Kept.nres_eq_resV hrep.1 hlb] at hgb
    xcut .ask
    · exact ⟨⟨by show s.regs.rsp.toBitVec - 40#64 = _; rw [hsp], hsaved, hdf, hkept⟩, ⟨hdi, hsi, hdx⟩, hstat, hnone,
        by have : x.σ.store.resBit x.a.b = false := by simpa using hgb
           rw [this, Bool.and_false]⟩
    · simp only [CMem, FTop, FMid, KCells, StoreCells2]
      rw [← hsp, ← h14, ← h15, ← hr8, show setAddr (P.pi x.x.kept) x.a.a x.a.b = s.regs.rax.toBitVec from hrax.symm]
      xsep hm
  · have hga : x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32 = 0#32 := by assumption
    have hgb : x.x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32 &&& 1024#32 = 0#32 := by assumption
    rw [hdi] at hga
    rw [hsi] at hgb
    have hna := ConLecheX86.F2.Prove.Kept.guard_eq x.x.img.us x.a.a
    have hnb := ConLecheX86.F2.Prove.Kept.guard_eq x.x.img.us x.a.b
    rw [hga, ConLecheX86.F2.Prove.Kept.nres_eq_resV hrep.1 hla] at hna
    rw [hgb, ConLecheX86.F2.Prove.Kept.nres_eq_resV hrep.1 hlb] at hnb
    xcut (.body x.x (x.φ - 1))
    · exact ⟨⟨by show s.regs.rsp.toBitVec - 40#64 = _; rw [hsp], hsaved, hdf, hkept⟩, ⟨hdi, hsi, hdx⟩, hstat,
        probeV_res hnone (by simpa using hna) (by simpa using hnb), hrep, KGeom.refl _, fun _ _ _ => rfl,
        Nat.le_refl _⟩
    · simp only [CMem, FTop, FMid, KCells, StoreCells2]
      rw [← hsp, ← h14, ← h15, ← hr8, show setAddr (P.pi x.x.kept) x.a.a x.a.b = s.regs.rax.toBitVec from hrax.symm]
      xsep hm

set_option maxHeartbeats 8000000 in
/-- **`defeq__ask`**: `pm_get_l`; its answer returned, or on to the body. -/
theorem r_ask {k : Nat} {bodyF : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool}
    (hk : XInfixAt ConLecheX86.F2.Prove.F7.V13.Defeq.code k)
    (hKd : ∀ fe f e d a b, (K fe (f + 1) e).defeq d a b =
      memoB fe e (fun d a b => bodyF e (K fe f e) fe d a b) d a b)
    (P : PairKView V) {ng : Nat} (hng : ng + 512 ≤ cStackSlack)
    (hpg : (pmGetLK V ng).Meets 0 (Kraken.Labels.label! "pm_get_l"))
    (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K P n x R ra t).Region ((defeqC V K n).Outcome 0 x R ra t) .ask := by
  xenter hk
  obtain ⟨hs, ⟨hdi, hsi, hdx⟩, hst, hnone, hbits⟩ := hpre
  obtain ⟨-, -, -, hla, hlb, hrep, hφn, hφt, -, -, -, hφ1, -, hab⟩ := id hst
  obtain ⟨hrd, hwr⟩ := fr_acc V hst hs
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := fr_lits s.regs.rsp.toBitVec
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  have hka := key_lo (b := x.a.b) ha32
  have hkb := key_hi ha32 hb32
  simp only [CMem, FTop, FMid]
  rw [fr_top hs, l1, l2, l3, l4, l5, l6]
  xrun hk
  refine wpS_ent ?_ (fcall V K (P := P) (φ1 := x.φ - 1) (X := ((t.regs.rsp.toBitVec - 40#64) ↦₆₄
      ConLecheX86.Prove.Kept.PairImg.key x.a.a x.a.b) ∗
      ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ setAddr (P.pi x.x.kept) x.a.a x.a.b) ∗
      (((t.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.rdx.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 4 ∗
        memRegion (t.regs.rsp.toBitVec - 12#64) 4 ∗ memRegion (t.regs.rsp.toBitVec - 8#64) 8) ∗
      (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec))
    (F := FTop V x P R ra t (((t.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.rdx.toBitVec) ∗
      memRegion (t.regs.rsp.toBitVec - 16#64) 4 ∗ memRegion (t.regs.rsp.toBitVec - 12#64) 4 ∗
      memRegion (t.regs.rsp.toBitVec - 8#64) 8)) hst (by xtgt) hpg (⟨x.a.a, x.a.b⟩ : HH) hng (by exact hs) hrep
    (KGeom.refl _) (Nat.sub_le _ _) (Nat.le_trans (Nat.sub_le _ _) hφt) ⟨hdi, hsi, hla, hlb⟩
    (by simp only [FTop]; xent) ?_)
  · simp only [CMem, FTop]
    rw [fr_top hs, l1, l2, l3, l4, l5, l6]
    xent
  · intro s2 v σ2 x2 φ2 hm2 hres2 hs2 hrep2 hG2 hX2 hφ2 hpk2
    have hv : (if x.fe.ovl.isEmpty then none else x.σ.getP x.e (x.a.a, x.a.b)) = v ∧ x.σ = σ2 := by
      have h : probePhase x.fe x.e x.a.a x.a.b x.σ = .ok (v, σ2) := hm2
      unfold probePhase at h
      injection h with h; injection h with h1 h2; exact ⟨h1, h2⟩
    obtain ⟨hv, rfl⟩ := hv
    have hpv := (probeV_phase hnone hbits).trans hv
    have hax : s2.regs.rax.toBitVec.toNat = pgCode v := hres2
    obtain ⟨hrd2, -⟩ := fr_acc V hst hs2
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := fr_lits s2.regs.rsp.toBitVec
    simp only [CMem, FTop]
    rw [fr_top hs2, m1, m2, m3, m4, m5, m6]
    xrun hk
    · have hz : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
      have hn := pg_none hax hz
      xcut (.body x2 φ2)
      · exact ⟨hs2, ⟨hka, hkb, hdx⟩, hst, hpv.trans hn, hrep2, hG2, hpk2, hφ2⟩
      · refine Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
          (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left
            (SepProp.sepConj_mono_left (pointsTo64_memRegion _ s.regs.rdx.toBitVec)))))))) ?_
        rw [fr_top hs2, m1, m2, m3, m4, m5, m6]
        xsep hm
    · have hz : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
      obtain ⟨r, hr, hr1⟩ := pg_some hax hz
      obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by omega⟩
      xend
      refine fret V K hst (P := P) (M := ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.rdx.toBitVec) ∗
        memRegion (t.regs.rsp.toBitVec - 16#64) 4 ∗ memRegion (t.regs.rsp.toBitVec - 12#64) 4 ∗
        memRegion (t.regs.rsp.toBitVec - 8#64) 8) r x.σ x2 φ2
        (SepProp.sepConj_mono_left (pointsTo64_memRegion _ _))
        (by show s2.regs.rsp.toBitVec + 48#64 = _; rw [hs2.1]; bv_omega) hs2.2.2.1 hs2.2.1 hs2.2.2.2
        (by rw [hKd]; exact memo_hit hab (by rw [probe_run, hpv.trans hr])) (hit_sub hr1) hrep2 hG2 hX2
        (Nat.le_trans hφ2 (Nat.sub_le _ _)) hpk2 ?_
      simp only [CMem, FTop]
      rw [fr_top hs2, m1, m2, m3, m4, m5, m6]
      xsep hm

end ConLecheX86.F2.Prove.F7.Defeq
