import ConLecheX86.F2.Prove.Head.WmIotaFacts
import ConLecheX86.F2.Prove.Head.WmIotaKept
import ConLecheX86.F2.Prove.Head.WmIotaKeep

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName)

namespace ConLecheX86.F2.Prove.F7.WmIota

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7.IotaRec (rulesOff)

theorem meas_entry {h : Nat} (hh : h < 2 ^ 32) : 2 ^ 71 + h < 2 ^ 72 := by lia

theorem word1 (r : BitVec 64) : r - 72#64 + 8#64 = r - 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem word3 (r : BitVec 64) : r - 72#64 + 24#64 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem meas_go {j : Nat} (hj : j < 2 ^ 32) : 2 ^ 69 + (j + 1) < 2 ^ 70 := by lia

section Regions

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- Another state with the same words of `r9` and `r10`. -/
theorem Way.regs_keep {x : A W} {s s' : MachineData} {y : Way} (h : y.regs W x s) (a : s'.regs.r9 = s.regs.r9) (b : s'.regs.r10 = s.regs.r10) : y.regs W x s' := by
  cases y with
  | have0 h' cj usj cvj nP nF ind => exact ⟨h.1, by rw [a]; exact h.2.1, by rw [b]; exact h.2.2⟩
  | _ => trivial

omit [XHost] in
/-- `r11` is 0 for the major that is no constructor's application as it stands, and for it alone. -/
theorem way_prep {y : Way} {v : BitVec 64} (h : v.toNat = y.num) (h0 : BitVec.setWidth 32 v = 0#32) : y = .prep := by
  have h1 := congrArg BitVec.toNat h0
  rw [BitVec.toNat_setWidth, h] at h1
  cases y with
  | prep => rfl
  | _ => exact absurd h1 (by simp [Way.num])

omit [XHost] in
theorem way_not {y : Way} {v : BitVec 64} (h : v.toNat = y.num) (h0 : (BitVec.setWidth 32 v == 0#32) = false) : y ≠ .prep := by
  rintro rfl
  have h1 : v = 0#64 := BitVec.eq_of_toNat_eq h
  rw [h1] at h0; exact absurd h0 (by decide)

set_option maxHeartbeats 4000000 in
/-- The entry: the raw major's spine is walked. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : A W) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts W K n x R ra t).Region ((wmIotaC W K n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨rfl, hsp, hsaved, hdf, hkept, hEA⟩ := hpre
  obtain ⟨hdi, hsi, hdx, hcx, h8, hlive, hr, hc, hty, hrn, hcn⟩ := id hEA.hregs
  have hm32 : x.a.m < 2 ^ 32 := hlive.lt32 hEA.hrep.1.wf
  xrun hk
  xcut (.w 0 x.a.m)
  · refine ⟨hEA, ⟨rfl, hsaved, hdf, hkept, hdi, hsi, hdx, hcx, rfl⟩, sw32 hcx hm32, ?_, hlive, rfl, rfl⟩
    first | rfl | trivial
  · exact hm
  · exact meas_entry hm32

set_option maxHeartbeats 16000000 in
/-- `wm_iota__go`: the frame; the kept short way for a major that is no constructor's application as it stands. -/
theorem r_go (hs : W.Stk) {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : A W) (R : SepProp) (ra : Int64) (t : MachineData) (y : Way) :
    (cuts W K n x R ra t).Region ((wmIotaC W K n).Outcome 0 x R ra t) (.go y) := by
  xenter hk
  obtain ⟨hEA, hp, h11, hyr, hrun⟩ := hpre
  obtain ⟨hdi, hsi, hdx, hcx, h8, hlive, hr, hc, hty, hrn, hcn⟩ := id hEA.hregs
  have h14 : s.regs.r14.toBitVec = x.S := (congrArg _ hp.hsaved.2.2.2.2.1).trans hEA.h14
  have hrep := hEA.hrep
  have hacc := hEA.hacc
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  simp only [EMem, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  rw [← h14]
  xrun hk
  case ht =>
    xend
    unfold wmIotaC
    rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
    exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted hp.hsaved.2.2.2.2.1 hp.hsaved.2.2.2.2.2 hp.hdf hp.hkept
      (end_any hm (by xent))
  case h.hf =>
    rename_i hguard
    have hrs : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := congrArg _ hp.hsp
    have hlo1 : x.lo.toNat + cStackSlack ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hguard; exact Nat.le_trans hEA.hlo hguard
    have h0 : E0 W n x t := ⟨hEA, by rw [← hrs]; exact hlo1⟩
    have h72 : x.lo.toNat + 72 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; lia
    obtain ⟨hsr, hsw⟩ : StackAt 72 s.regs.rsp.toBitVec := (hrs ▸ hEA.harea : StackArea x.lo s.regs.rsp.toBitVec).guard h72
    rw [frame9 h72]
    obtain ⟨ws, lim, o, hR, hcr, hlim, hwr, hbN, hE⟩ := IotaRecA.crec_split hEA.hxi hrep.2.2.1.1 hacc.2.2.1
    have ho6 := hcr.1
    obtain ⟨-, hcn1, hcl, hct, hck, hci, hcm, hcp, hcrl, hcru⟩ := id hcr
    have hbx : s.regs.rdi.toBitVec = x.a.base + BitVec.ofNat 64 (8 * o) := by rw [hp.hdi, hR]
    have htl : LiveE x.σ.store x.a.cv.type := by
      obtain ⟨_, he⟩ := Option.isSome_iff_exists.1 hty; exact live_of_decodeE he
    have ht32 : x.a.cv.type < 2 ^ 32 := htl.lt32 hrep.1.wf
    have hm32 : x.a.m < 2 ^ 32 := hlive.lt32 hrep.1.wf
    have hrb := handle_bounds hrep.1.wf (ConLecheX86.Link.node?_of_viewE hr)
    have hr32 : x.a.r < 2 ^ 32 := hrb.2
    have hr0 : 0 < x.a.r := Nat.pos_of_ne_zero fun e => by have h1 := hrb.1; rw [e] at h1; exact absurd h1 (by decide)
    have hmI32 : x.a.mI < 2 ^ 32 := by rw [← hcm]; exact Nat.mod_lt _ (by decide)
    have hbl : 8 * ws.length ≤ 2 ^ 64 := by lia
    have htab := hs.krep_rks hrep
    obtain ⟨hw1, hw2⟩ := rk_wr hs (S := s.regs.r14.toBitVec) hrep (h14 ▸ hacc) x.a.r
    obtain ⟨o', ho⟩ : ∃ o', BitVec.ofNat 64 (16 * rkPlace x.a.r) = o' := ⟨_, rfl⟩
    rw [ho] at hw1 hw2
    have hrd1' : RdOK _ 8 := RdOK.of_wr hw1
    rw [kcells_at hs hrep s.regs.r14.toBitVec x.B x.a.r, ho]
    have e8 : s.regs.rsp.toBitVec - 72#64 + 8#64 = s.regs.rsp.toBitVec - 64#64 := word1 _
    have e24 : s.regs.rsp.toBitVec - 72#64 + 24#64 = s.regs.rsp.toBitVec - 48#64 := word3 _
    have hfp : ∀ s' : MachineData, s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 72#64 → s'.df = s.df → Kept s s' → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 →
        s'.regs.rbx = s.regs.rdi → s'.regs.rbp = s.regs.rsi → s'.regs.r12.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec) → FP W x t s' :=
      fun s' a b c d e f g h => ⟨by rw [a, hrs], b.trans hp.hdf,
        ⟨c.1.trans hp.hkept.1, c.2.1.trans hp.hkept.2.1, c.2.2.1.trans hp.hkept.2.2.1, c.2.2.2.trans hp.hkept.2.2.2⟩, d.trans hp.hsaved.2.2.2.2.1,
        e.trans hp.hsaved.2.2.2.2.2, (congrArg _ f).trans hp.hdi, (congrArg _ g).trans hp.hsi, by rw [h]; exact sw32 hp.hdx hr32⟩
    have e12 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat = x.a.r := sw32 hp.hdx hr32
    obtain ⟨hv1, hv2, hv3, hv4, -, -⟩ := id hp.hsaved
    have hmem : ∀ m : DataMem, m ⊨ ((s.regs.rsp.toBitVec - 72#64) ↦₆₄ s.regs.r8.toBitVec) ∗ ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗ ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((((s.regs.r14.toBitVec + o' + 56623104#64) ↦₆₄ (hs.rks x.x).getD (2 * rkPlace x.a.r) 0#64) ∗
          ((s.regs.r14.toBitVec + o' + 56623112#64) ↦₆₄ (hs.rks x.x).getD (2 * rkPlace x.a.r + 1) 0#64) ∗ rkOff hs s.regs.r14.toBitVec x.B x.x x.a.r) ∗
          (((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((s.regs.r14.toBitVec + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗ ((s.regs.r14.toBitVec + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗
          memRegion (s.regs.rsp.toBitVec - 64#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 56#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 48#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗
          memRegion x.lo ((s.regs.rsp.toBitVec - 72#64).toNat - x.lo.toNat)) ∗ R →
        m ⊨ FMem0 W x R ra t x.x x.φ (s.regs.rsp.toBitVec - 72#64) := by
      intro m hm
      simp only [FMem0, FMem]
      rw [frame_rel, e8, e24, ← hv1, ← hv2, ← hv3, ← hv4, ← hp.h8, ← h14, kcells_at hs hrep s.regs.r14.toBitVec x.B x.a.r, ho]
      simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      xsep hm
    xrun hk
    ·
      have hy : y = .prep := way_prep h11 (by assumption)
      have hrun' : Run W K n x x.σ = prepWay x.fe x.e (K x.fe n x.e) x.a.d x.a.c x.a.r x.a.cv x.a.mI x.a.isK x.a.rules x.a.m x.σ := by subst hy; exact hrun
      rw [rk_off e12, ho]
      xrun hk
      ·
        rename_i heq
        have hk1 : (rkK (hs.rks x.x) x.a.r).toNat = x.a.r := (congrArg BitVec.toNat heq).symm.trans e12
        xcut (.sh x.σ x.x)
        · exact ⟨h0, hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, sw32 hp.hcx hm32, SP.start W hEA, hrun'.trans (prep_hit (short_yes htab hr0 hr32 hk1))⟩
        · exact hmem _ hm
      ·
        rename_i hne
        have hk1 : (rkK (hs.rks x.x) x.a.r).toNat ≠ x.a.r := fun e => by
          rw [beq_eq_false_iff_ne] at hne
          exact hne (BitVec.eq_of_toNat_eq (e12.trans e.symm))
        have hrunP : Run W K n x x.σ = peeled x.a.cv x.a.mI (y.rest W K n x) x.σ := by
          rw [hrun', prep_miss (short_no htab hr0 hr32 hk1), hy]; rfl
        refine wpS_crec W 2 0 16 .W32 (S := s.regs.r14.toBitVec) (B := x.B) (xc := x.x) (by rw [kcells_at hs hrep s.regs.r14.toBitVec x.B x.a.r, ho]; xent) hE hwr hbl hbx rfl
          (by decide) (by lia) fun hrd1 hok1 => ?_
        refine wpS_crec W 3 0 24 .W32 (S := s.regs.r14.toBitVec) (B := x.B) (xc := x.x) (by rw [kcells_at hs hrep s.regs.r14.toBitVec x.B x.a.r, ho]; xent) hE hwr hbl hbx rfl
          (by decide) (by lia) fun hrd2 hok2 => ?_
        simp only [Nat.mul_zero] at hrd1 hrd2
        xrun hk
        xcut (.peel y (x.a.mI + 1) x.a.cv.type)
        · refine ⟨h0, hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, sw32 hp.hcx hm32, h11, Way.regs_keep W hyr rfl rfl, hrunP, ?_, ?_, ?_, Nat.le_refl _, htl, rfl⟩
          · exact (congrArg (fun v => (BitVec.setWidth 64 (BitVec.ofNat 32 v)).toNat) hct).trans (zx32 ht32)
          · show (BitVec.setWidth 64 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (ws.getD (o + 3) 0#64) 0 32)) + 1#64).toNat = x.a.mI + 1
            have e : (BitVec.setWidth 64 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (ws.getD (o + 3) 0#64) 0 32))).toNat = x.a.mI :=
              (congrArg (fun v => (BitVec.setWidth 64 (BitVec.ofNat 32 v)).toNat) hcm).trans (zx32 hmI32)
            rw [BitVec.toNat_add, e]; simp only [BitVec.toNat_ofNat]; lia
          · first | trivial | exact Nat.succ_le_succ (Nat.zero_le _)
        · exact hmem _ hm
        · exact meas_go hmI32
    ·
      have hy : y ≠ .prep := way_not h11 (by assumption)
      have hrunP : Run W K n x x.σ = peeled x.a.cv x.a.mI (y.rest W K n x) x.σ := by
        cases y with
        | prep => exact absurd rfl hy
        | _ => exact hrun
      refine wpS_crec W 2 0 16 .W32 (S := s.regs.r14.toBitVec) (B := x.B) (xc := x.x) (by rw [kcells_at hs hrep s.regs.r14.toBitVec x.B x.a.r, ho]; xent) hE hwr hbl hbx rfl
        (by decide) (by lia) fun hrd1 hok1 => ?_
      refine wpS_crec W 3 0 24 .W32 (S := s.regs.r14.toBitVec) (B := x.B) (xc := x.x) (by rw [kcells_at hs hrep s.regs.r14.toBitVec x.B x.a.r, ho]; xent) hE hwr hbl hbx rfl
        (by decide) (by lia) fun hrd2 hok2 => ?_
      simp only [Nat.mul_zero] at hrd1 hrd2
      xrun hk
      xcut (.peel y (x.a.mI + 1) x.a.cv.type)
      · refine ⟨h0, hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, sw32 hp.hcx hm32, h11, Way.regs_keep W hyr rfl rfl, hrunP, ?_, ?_, ?_, Nat.le_refl _, htl, rfl⟩
        · exact (congrArg (fun v => (BitVec.setWidth 64 (BitVec.ofNat 32 v)).toNat) hct).trans (zx32 ht32)
        · show (BitVec.setWidth 64 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (ws.getD (o + 3) 0#64) 0 32)) + 1#64).toNat = x.a.mI + 1
          have e : (BitVec.setWidth 64 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (ws.getD (o + 3) 0#64) 0 32))).toNat = x.a.mI :=
            (congrArg (fun v => (BitVec.setWidth 64 (BitVec.ofNat 32 v)).toNat) hcm).trans (zx32 hmI32)
          rw [BitVec.toNat_add, e]; simp only [BitVec.toNat_ofNat]; lia
        · first | trivial | exact Nat.succ_le_succ (Nat.zero_le _)
      · exact hmem _ hm
      · exact meas_go hmI32

end Regions

end ConLecheX86.F2.Prove.F7.WmIota
