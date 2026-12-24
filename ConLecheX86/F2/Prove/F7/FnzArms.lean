import ConLecheX86.F2.Prove.F7.FormerNeverZero
import ConLecheX86.F2.Prove.F7.FnzRet
import ConLecheX86.F2.Prove.F7.KZero
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aCode
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.Prove.F7.FnzArms
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.FnzArms
open_if_ns ConLecheX86.Prove

open ConLecheX86.Prove.F7.FormerSortLoop (zext32 wpS_ent end_any live_of_decode)
open_if_ns ConLecheX86.Prove.F7.FnzArms
open ConLecheX86.Prove.F7.FormerNeverZero (Cut lo32_read)
open ConLecheX86.F2.Prove.F7.FormerNeverZero (cuts ResendPre WalkPre outcomeCL ret_out40)

/-- A place that holds the first `n` handles holds the first `m ≤ n`. -/
theorem holds_mono {L : KLoc} {img : StoreImg2} {e : EnvImg} {m n : Nat} {l : List Handle}
    (h : ConLecheX86.F2.Prove.F7.KLoc.Holds img e n l L) (hm : m ≤ n) :
    ConLecheX86.F2.Prove.F7.KLoc.Holds img e m l L := by
  cases L with
  | arena q =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨by omega, fun i hi => h2 i (by omega)⟩
  | env b q =>
    obtain ⟨h0, h1, h2⟩ := h
    exact ⟨h0, by omega, fun i hi => h2 i (by omega)⟩
  | buf a cs =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨by omega, h2, fun i hi => h3 i (by omega)⟩

theorem crec_where' {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH} {rax rdx : BitVec 64}
    [XHost] (hr : EnvRep st V img e) (hacc : EnvAcc e) (h : CRecAt e c rax rdx)
    (hne : 0 < e.rws.length → e.rb ≠ e.eb)
    (S : BitVec 64) :
    ∃ (base : BitVec 64) (ws : List (BitVec 64)) (lim o : Nat) (Rest : SepProp),
      rax = base + BitVec.ofNat 64 (8 * o) ∧ rdx = base ∧ CRecOK ws lim o c ∧ lim ≤ ws.length ∧
      EnvCells S e = (base ↦₆₄* ws) ∗ Rest ∧ WrOK base (8 * ws.length) ∧
      base.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ (base = e.eb ∨ base = e.rb) ∧ areaWs e base = ws := by
  obtain ⟨o, ⟨hax, hdx, hc⟩ | ⟨hax, hdx, hc⟩⟩ := h
  · refine ⟨e.eb, e.ews, e.et, o, FnzBase.EnvState S e ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗
      (e.rb ↦₆₄* e.rws), hax, hdx, hc, hr.et_le, ?_, hacc.1, (by have := hr.eb_geom.2; omega), Or.inl rfl, ?_⟩
    · unfold EnvCells FnzBase.EnvState; ac_rfl
    · unfold areaWs; simp
  · refine ⟨e.rb, e.rws, e.rt, o, FnzBase.EnvState S e ∗ (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗
      (e.mb ↦₆₄* e.mws), hax, hdx, hc, hr.rt_le, ?_, hacc.2.2.2, (by have := hr.rb_geom.2; omega), Or.inr rfl, ?_⟩
    · unfold EnvCells FnzBase.EnvState; ac_rfl
    · have ho6 := hc.1
      have hrt := hr.rt_le
      unfold areaWs; simp [hne (by omega)]

section Proof

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **A callee's give-up is the function's** (`rmC.out_end_of` through `outcomeCL`; stated for this contract
because the unifier does not see `rmC` through `formerNeverZeroC`). -/
theorem out_end_of' {n : Nat} {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) FNZB} {F : SepProp} {ra : Int64}
    {t t' st : MachineData} {pc : Int64}
    (h : ConLecheX86.Prove.Exit.GiveUpAt t' pc st) (h14 : t'.regs.r14 = t.regs.r14)
    (h15 : t'.regs.r15 = t.regs.r15) (hk : Kept t t') (hm : st.dmem ⊨ anyHeap ∗ F) :
    (formerNeverZeroC W K n).Outcome 0 x F ra t ⟨st, pc⟩ := by
  rw [outcomeCL]
  exact ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) h h14 h15 hk hm

set_option maxHeartbeats 4000000 in
theorem r_resend {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.FormerNeverZero.code k) (n nd : Nat) (hnd : nd ≤ 65536)
    (hK : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (hfsl : (formerSortLoopC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "former_sort_loop"))
    (hilp : (instLPK W nd).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hls : (lvlSubstK W nd).Meets 0 (Kraken.Labels.label! "lvl_subst"))
    (hz : F2.Prove.Lvl.Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) FNZB) (R : SepProp) (ra : Int64) (t : MachineData)
    (r : Handle) (v : NodeE)
    (heb : 0 < x.x.env.rws.length → x.x.env.rb ≠ x.x.env.eb) :
    (cuts W K n x R ra t).Region ((formerNeverZeroC W K n).Outcome 0 x R ra t) (.resend r v) := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, hbp, h12, h13, hax, hcx, hS14, hB15, hal, hlo1, harea, hlo, hφn, hφt,
    hpi, hvw, hnf, hrep, hacc, hxi, hxacc, hlty, hdecs⟩ := hpre
  have hb := FnzFrame.t_of_s40 hsp
  have ht40 : 40 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp]; exact FnzFrame.sub40_toNat ht40
  have hS : x.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : x.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  obtain ⟨base, ws, lim, o, Rest, haxC, hbpC, hcrec, hlimw, hEC, hwrB, hgeoB, hbOr, hwsEq⟩ :=
    crec_where' hrep.2.2.1.1 hacc.2.2.1 hxi.1 heb x.S
  have ho6 := hcrec.1
  have hwl : o + 6 ≤ ws.length := by omega
  have hbx' : s.regs.rbx.toBitVec = base + BitVec.ofNat 64 (8 * o) := by rw [hbx, haxC]
  have hbp' : s.regs.rbp.toBitVec = base := by rw [hbp, hbpC]
  have hEnv : (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x.x.env = (s.regs.rbp.toBitVec ↦₆₄* ws) ∗ Rest := by
    rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl, hEC, hbp']
  have hlps : ListAt ws lim (FnzFrame.lpsOff ws o) x.a.cvT.lps := FnzFrame.crec_lps_list hcrec
  have hq0 : FnzFrame.lpsOff ws o + listWords x.a.cvT.lps.length ≤ lim := hlps.1
  have hlw1 : 1 ≤ listWords x.a.cvT.lps.length := by unfold listWords; omega
  have hq0lt : FnzFrame.lpsOff ws o < ws.length := by omega
  have hlr : LiveE x.σ.store r := by unfold LiveE; rw [hvw]; rfl
  obtain ⟨htagr, hflr, hr1, hr2, hr32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hrep.1 hvw
  have hax2 : s.regs.rax.toBitVec.toNat + 2 < x.x.img.us.length := by omega
  have hrC : RdOK s.regs.rbx.toBitVec 32 := by
    rw [hbx']; exact (RdOK.of_wr hwrB).sub (8 * o) 32 (by omega)
  have hrbp : RdOK s.regs.rbp.toBitVec (8 * ws.length) := by rw [hbp']; exact RdOK.of_wr hwrB
  have hB1 : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [← hB]; exact hacc.1.2.1
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [← hS]; exact hacc.1.1
  have hd12 : (s.regs.rbx.toBitVec + 12#64 - s.regs.rbp.toBitVec).toNat = 8 * o + 12 := by
    rw [hbx', hbp']; exact FnzFrame.crec_off (by omega)
  have hd16 : (s.regs.rbx.toBitVec + 16#64 - s.regs.rbp.toBitVec).toNat = 8 * o + 16 := by
    rw [hbx', hbp']; exact FnzFrame.crec_off (by omega)
  have hi12 : (s.regs.rbx.toBitVec + 12#64 - s.regs.rbp.toBitVec).toNat / 8 = o + 1 := by rw [hd12]; omega
  have hb12 : 8 * ((s.regs.rbx.toBitVec + 12#64 - s.regs.rbp.toBitVec).toNat % 8) = 32 := by rw [hd12]; omega
  have hi16 : (s.regs.rbx.toBitVec + 16#64 - s.regs.rbp.toBitVec).toNat / 8 = o + 2 := by rw [hd16]; omega
  have hb16 : 8 * ((s.regs.rbx.toBitVec + 16#64 - s.regs.rbp.toBitVec).toNat % 8) = 0 := by rw [hd16]; omega
  have hq0e : (BitVec.setWidth 64 (BitVec.setWidth 32
      (ws.getD ((s.regs.rbx.toBitVec + 12#64 - s.regs.rbp.toBitVec).toNat / 8) 0#64 >>>
        (8 * ((s.regs.rbx.toBitVec + 12#64 - s.regs.rbp.toBitVec).toNat % 8))))).toNat
      = FnzFrame.lpsOff ws o := by
    rw [hi12, hb12]; exact FnzFrame.crec_lps_off hcrec rfl
  have hwslt : ws.length < 2 ^ 64 := by omega
  have hq0v : (BitVec.setWidth 64 (BitVec.setWidth 32
      (ws.getD ((s.regs.rbx.toBitVec + 12#64 - s.regs.rbp.toBitVec).toNat / 8) 0#64 >>>
        (8 * ((s.regs.rbx.toBitVec + 12#64 - s.regs.rbp.toBitVec).toNat % 8)))))
      = BitVec.ofNat 64 (FnzFrame.lpsOff ws o) := by
    apply BitVec.eq_of_toNat_eq
    rw [hq0e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hty := FnzFrame.crec_type hcrec (i := o + 2) rfl
  have hcnt := FnzFrame.lps_count hlps (i := FnzFrame.lpsOff ws o) rfl
  have hq0t : (BitVec.ofNat 64 (FnzFrame.lpsOff ws o)).toNat = FnzFrame.lpsOff ws o := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h8q : (BitVec.ofNat 64 (FnzFrame.lpsOff ws o) * 8#64).toNat = 8 * FnzFrame.lpsOff ws o := by
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  have hq8 : (BitVec.ofNat 64 (FnzFrame.lpsOff ws o) * 8#64).toNat / 8 = FnzFrame.lpsOff ws o := by
    rw [h8q]; omega
  have hr8v : (BitVec.setWidth 64 (BitVec.setWidth 32
      (ws.getD ((BitVec.ofNat 64 (FnzFrame.lpsOff ws o) * 8#64).toNat / 8) 0#64))).toNat
      = x.a.cvT.lps.length := by rw [hq8]; exact hcnt
  have hdiaddr : s.regs.rbp.toBitVec + BitVec.ofNat 64 (FnzFrame.lpsOff ws o) * 8#64 + 4#64
      = (KLoc.env base (2 * FnzFrame.lpsOff ws o + 1)).addr s.regs.r15.toBitVec := by
    rw [hbp']; exact FnzFrame.lps_addr_reg hq0t _
  have hdiaddrT : s.regs.rbp.toBitVec + BitVec.ofNat 64 (FnzFrame.lpsOff ws o) * 8#64 + 4#64
      = (KLoc.env x.a.base (2 * FnzFrame.lpsOff ws o + 1)).addr t.regs.r15.toBitVec := by
    rw [hbp]; exact FnzFrame.lps_addr_reg hq0t _
  have hksHolds : ∀ m : Nat, m ≤ x.a.cvT.lps.length →
      ConLecheX86.F2.Prove.F7.KLoc.Holds x.x.img x.x.env m x.a.cvT.lps (KLoc.env x.a.base (2 * FnzFrame.lpsOff ws o + 1)) := by
    intro m hm
    rw [hbpC]
    exact FnzFrame.lps_holds hbOr hwsEq hlimw hlps hm
  have hksHolds' : ∀ m : Nat, m ≤ x.a.cvT.lps.length →
      ConLecheX86.F2.Prove.F7.KLoc.Holds x.x.img x.x.env m x.a.cvT.lps (KLoc.env base (2 * FnzFrame.lpsOff ws o + 1)) :=
    fun m hm => FnzFrame.lps_holds hbOr hwsEq hlimw hlps hm
  have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have h := harea.below (n := 48) (by unfold cStackSlack at hlo1; omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 from by
      rw [hsp]; bv_omega] at h
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hrok48 : RdOK s.regs.rsp.toBitVec 48 := by
    have h := (StackArea.guard (slack := 40) harea (by unfold cStackSlack at hlo1; omega)).1
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec from by rw [hsp]] at h
  have hneed0 : x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat := by
    unfold cStackSlack at hlo1; omega
  have hlo8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; omega
  refine wpS_ent (P' := FnzFrame.FrameSD ra t x.a.D s.regs.rsp.toBitVec ∗
      ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ x.a.vs.cells ∗
        memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) ?_ ?_
  · rw [FnzFrame.frame_rel40D hb, ← hsp]
    exact fun _ h => h
  simp only [FnzFrame.FrameSD, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  rw [hEnv]
  simp only [hS, hB]
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.x.img.us) (by xent) hB1 (fun hU => ?_)
  obtain ⟨ru2, au2⟩ := hU.unit s.regs.rax.toBitVec 8 2 rfl hax2
  xstep 3
  rw [hq0v]
  xrun hk
  ·
     have htagF : (BitVec.setWidth 32 s.regs.rcx.toBitVec == 3#32) = false := by assumption
     have hnsort : ∀ u, v ≠ .sort u := by
       intro u he
       subst he
       have h3 : BitVec.setWidth 32 s.regs.rcx.toBitVec = 3#32 := by
         apply BitVec.eq_of_toNat_eq
         rw [BitVec.toNat_setWidth, hcx]
         rfl
       rw [h3] at htagF
       exact absurd htagF (by decide)
     xcut (.walk r v)
     · refine ⟨hsp, hdf, hkept, h14, h15, hbx, hbp, h12, h13, hax, hcx,
         ⟨FnzFrame.lpsOff ws o, hdiaddrT, hr8v, hksHolds _ (Nat.min_le_left _ _)⟩,
         h12, ?_, holds_mono hxi.2 (Nat.min_le_right _ _), hS14, hB15, hal, hlo1, harea, hlo, hφn, hφt,
         hpi, hvw, hnf, hnsort, hrep, hacc, hxi, hxacc, hlty, hdecs⟩
       first
       | (have hu : (BitVec.setWidth 64 (BitVec.setWidth 32
             (ws.getD ((BitVec.ofNat 64 (FnzFrame.lpsOff ws o) * 8#64).toNat / 8) 0#64))).ult
               s.regs.r13.toBitVec = false := by assumption
          have h1 : ¬ ((BitVec.setWidth 64 (BitVec.setWidth 32
             (ws.getD ((BitVec.ofNat 64 (FnzFrame.lpsOff ws o) * 8#64).toNat / 8) 0#64))).toNat <
               s.regs.r13.toBitVec.toNat) := by
            simp only [BitVec.ult, decide_eq_false_iff_not] at hu; exact hu
          show s.regs.r13.toBitVec.toNat = min x.a.cvT.lps.length x.a.usL.length
          omega)
       | (have hu : (BitVec.setWidth 64 (BitVec.setWidth 32
             (ws.getD ((BitVec.ofNat 64 (FnzFrame.lpsOff ws o) * 8#64).toNat / 8) 0#64))).ult
               s.regs.r13.toBitVec = true := by assumption
          have h1 : (BitVec.setWidth 64 (BitVec.setWidth 32
             (ws.getD ((BitVec.ofNat 64 (FnzFrame.lpsOff ws o) * 8#64).toNat / 8) 0#64))).toNat <
               s.regs.r13.toBitVec.toNat := by
            simp only [BitVec.ult, decide_eq_true_eq] at hu; exact hu
          show (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD
              ((BitVec.ofNat 64 (FnzFrame.lpsOff ws o) * 8#64).toNat / 8) 0#64))).toNat
              = min x.a.cvT.lps.length x.a.usL.length
          omega)
     · rw [FnzFrame.frame_rel40D hb, ← hsp]
       simp only [FnzFrame.FrameSD, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
       rw [hEnv]
       simp only [hS, hB]
       xsep hm
     all_goals exact (by decide : (1 : Nat) < 2)
  ·
     have htag : BitVec.setWidth 32 s.regs.rcx.toBitVec = 3#32 := by assumption
     have hte : tagOf (.e v) = 3 := by
       have h1 := congrArg BitVec.toNat htag
       simp only [BitVec.toNat_setWidth, hcx] at h1
       have h2 : tagOf (.e v) < 256 := by cases v <;> simp [tagOf]
       have h3 : (3#32 : BitVec 32).toNat = 3 := by decide
       omega
     obtain ⟨u, rfl⟩ : ∃ u, v = .sort u := by cases v <;> simp [tagOf] at hte <;> exact ⟨_, rfl⟩
     obtain ⟨hdl, hu32, hlo32⟩ := viewE_sort hrep.1 hvw
     have hrcxu : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat = u := by
       have h1 : (u64At x.x.img.us (r + 2)).toNat % 2 ^ 32 = (x.x.img.us.getD (r + 2) 0#32).toNat :=
         ConLecheX86.Prove.Store.u64At_low _ _
       rw [BitVec.toNat_setWidth] at hlo32
       have h2 := (x.x.img.us.getD (r + 2) 0#32).isLt
       rw [hax, BitVec.toNat_setWidth]
       omega
     xcallKX hls with (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x.x x.σ x.φ
       (⟨KLoc.env base (2 * FnzFrame.lpsOff ws o + 1), x.a.vs, x.a.cvT.lps, x.a.usL, u⟩ : ILA))
       (frame := F1)
     case hmem =>
       simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, ILA.xcells,
         KLoc.cells, emp_sepConj]
       rw [hEnv]
       simp only [hS, hB]
       xent
     case h14 => exact hS.symm
     case h15 => exact hB.symm
     case hregs =>
       refine ⟨⟨hdiaddr, by rw [h15]; exact h12, ?_, hrcxu,
         fun w hw => hdecs w (List.mem_of_mem_take hw)⟩, hdl⟩
       first
       | (have hu : (BitVec.setWidth 64 (BitVec.setWidth 32
             (ws.getD ((BitVec.ofNat 64 (FnzFrame.lpsOff ws o) * 8#64).toNat / 8) 0#64))).ult
               s.regs.r13.toBitVec = false := by assumption
          have h1 : ¬ ((BitVec.setWidth 64 (BitVec.setWidth 32
             (ws.getD ((BitVec.ofNat 64 (FnzFrame.lpsOff ws o) * 8#64).toNat / 8) 0#64))).toNat <
               s.regs.r13.toBitVec.toNat) := by
            simp only [BitVec.ult, decide_eq_false_iff_not] at hu; exact hu
          show s.regs.r13.toBitVec.toNat = min x.a.cvT.lps.length x.a.usL.length
          omega)
       | (have hu : (BitVec.setWidth 64 (BitVec.setWidth 32
             (ws.getD ((BitVec.ofNat 64 (FnzFrame.lpsOff ws o) * 8#64).toNat / 8) 0#64))).ult
               s.regs.r13.toBitVec = true := by assumption
          have h1 : (BitVec.setWidth 64 (BitVec.setWidth 32
             (ws.getD ((BitVec.ofNat 64 (FnzFrame.lpsOff ws o) * 8#64).toNat / 8) 0#64))).toNat <
               s.regs.r13.toBitVec.toNat := by
            simp only [BitVec.ult, decide_eq_true_eq] at hu; exact hu
          show (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD
              ((BitVec.ofNat 64 (FnzFrame.lpsOff ws o) * 8#64).toNat / 8) 0#64))).toNat
              = min x.a.cvT.lps.length x.a.usL.length
          omega)
     case hxi =>
       exact ⟨hksHolds' _ (Nat.min_le_left _ _), holds_mono hxi.2 (Nat.min_le_right _ _)⟩
     case hrep => exact hrep
     case hn => exact hφt
     case htop => exact hφt
     case hlo => exact hlo
     case hneed => show x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; exact hneed0
     case hacc => exact hacc
     case hxacc => exact ⟨trivial, hxacc⟩
     case harea => exact harea8
     case hal => exact hal0
     case hdf => exact hdf
     case hend =>
       intro ra' a' s' hg' hm'
       exact Runs.done (Or.inl (out_end_of' W K hg' h14 h15 hkept (end_any hm' (by xent))))
     case hret =>
       intro s1 u' σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
       obtain ⟨w1, hw1⟩ := Option.isSome_iff_exists.mp hres1.2
       obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp
         (ConLecheX86.Link.decodeL_isSome_of_view hrep1.1.wf hw1)
       have hu'32 : u' < 2 ^ 32 := (decL_bounds hrep1.1.wf hl).2
       have hrax1 : (afterCall s s1).regs.rax.toBitVec.toNat = u' := hres1.1
       have hmod : FormerNeverZero.modelFNZ K n x.a x.fe x.e x.σ
           = .ok ((ConLeche.Level.zeronessOf l).isNever, σ1) :=
         m_sort_arm (formerResSort_sort hpi hvw) hm1 hl
       simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, ILA.xcells,
         KLoc.cells, emp_sepConj]
       rw [hgeo1.2.2.1, hEnv]
       simp only [hS, hB]
       xrun hk
       refine F2.Prove.F7.wpS_callZeroness (V := ConLecheX86.F2.Prove.F7.KView.withEnv W) (F := ?F2) (by xtgt) hz
         (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x.x x.σ x.φ
           (⟨KLoc.env base (2 * FnzFrame.lpsOff ws o + 1), x.a.vs, x.a.cvT.lps, x.a.usL, u⟩ : ILA))
         x1 σ1 φ1
         (ILA.xcells ⟨KLoc.env base (2 * FnzFrame.lpsOff ws o + 1), x.a.vs, x.a.cvT.lps, x.a.usL, u⟩)
         u' l ?zmem ?z14 ?z15 ?zrdi hl hrep1.1 hlo (hacc.of_geom hgeo1) ?zarea ?zlo8 ?zal ?zdf ?zret ?zend
       case zmem =>
         simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, ILA.xcells,
           KLoc.cells, emp_sepConj]
         rw [hgeo1.2.2.1, hEnv]
         simp only [hS, hB]
         xent
       case z14 => exact hS.symm
       case z15 => exact hB.symm
       case zrdi =>
         show (BitVec.setWidth 64 (BitVec.setWidth 32 (afterCall s s1).regs.rax.toBitVec)).toNat % 2 ^ 32 = u'
         rw [zext32 hrax1 hu'32, Nat.mod_eq_of_lt hu'32]
       case zarea => exact harea8
       case zlo8 => exact hlo8
       case zal => exact hal0
       case zdf => first | rfl | exact hdf
       case zend =>
         intro ra' a' s' hg' hm'
         exact Runs.done (Or.inl (out_end_of' W K hg' h14 h15 hkept (end_any hm' (by xent))))
       case zret =>
         intro s2 hrax2
         have hrax2' : s2.regs.rax.toBitVec = BitVec.ofNat 64 (ConLecheX86.Prove.Lvl.Zeroness.zclass l) :=
           hrax2
         simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, ILA.xcells,
           KLoc.cells, emp_sepConj]
         rw [hgeo1.2.2.1, hEnv]
         simp only [hS, hB]
         xrun hk
         all_goals try (first
           | exact hrok48.sub 8 8 (by omega)
           | exact hrok48.sub 16 8 (by omega)
           | exact hrok48.sub 24 8 (by omega)
           | exact hrok48.sub 32 8 (by omega)
           | exact hrok48.sub 40 8 (by omega))
         ·
           have hflag : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
           have hnev : (ConLeche.Level.zeronessOf l).isNever = false := by
             cases hbn : (ConLeche.Level.zeronessOf l).isNever with
             | false => rfl
             | true =>
               exfalso
               have he := (low32_zclass_eq_zero_iff l).mpr hbn
               rw [hrax2', he] at hflag
               exact absurd hflag (by decide)
           xend
           refine ret_out40 W K (ConLeche.Level.zeronessOf l).isNever σ1 x1 φ1 hb hlo1 rfl rfl
             ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ⟨hmod, ?_, hrep1, hgeo1, hext1, hφ1, hext1_pk⟩ hm ?_
           · rw [hnev]; rfl
           · simp only [KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, KLoc.cells]
             rw [hgeo1.2.2.1, hEnv]
             simp only [hS, hB]
             xent
         ·
           have hflag : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
           have hnev : (ConLeche.Level.zeronessOf l).isNever = true :=
             (low32_zclass_eq_zero_iff l).mp (by rw [← hrax2']; exact hflag)
           xend
           refine ret_out40 W K (ConLeche.Level.zeronessOf l).isNever σ1 x1 φ1 hb hlo1 rfl rfl
             ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ⟨hmod, ?_, hrep1, hgeo1, hext1, hφ1, hext1_pk⟩ hm ?_
           · rw [hnev]; rfl
           · simp only [KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, KLoc.cells]
             rw [hgeo1.2.2.1, hEnv]
             simp only [hS, hB]
             xent
  ·
     have htagF : (BitVec.setWidth 32 s.regs.rcx.toBitVec == 3#32) = false := by assumption
     have hnsort : ∀ u, v ≠ .sort u := by
       intro u he
       subst he
       have h3 : BitVec.setWidth 32 s.regs.rcx.toBitVec = 3#32 := by
         apply BitVec.eq_of_toNat_eq
         rw [BitVec.toNat_setWidth, hcx]
         rfl
       rw [h3] at htagF
       exact absurd htagF (by decide)
     xcut (.walk r v)
     · refine ⟨hsp, hdf, hkept, h14, h15, hbx, hbp, h12, h13, hax, hcx,
         ⟨FnzFrame.lpsOff ws o, hdiaddrT, hr8v, hksHolds _ (Nat.min_le_left _ _)⟩,
         h12, ?_, holds_mono hxi.2 (Nat.min_le_right _ _), hS14, hB15, hal, hlo1, harea, hlo, hφn, hφt,
         hpi, hvw, hnf, hnsort, hrep, hacc, hxi, hxacc, hlty, hdecs⟩
       first
       | (have hu : (BitVec.setWidth 64 (BitVec.setWidth 32
             (ws.getD ((BitVec.ofNat 64 (FnzFrame.lpsOff ws o) * 8#64).toNat / 8) 0#64))).ult
               s.regs.r13.toBitVec = false := by assumption
          have h1 : ¬ ((BitVec.setWidth 64 (BitVec.setWidth 32
             (ws.getD ((BitVec.ofNat 64 (FnzFrame.lpsOff ws o) * 8#64).toNat / 8) 0#64))).toNat <
               s.regs.r13.toBitVec.toNat) := by
            simp only [BitVec.ult, decide_eq_false_iff_not] at hu; exact hu
          show s.regs.r13.toBitVec.toNat = min x.a.cvT.lps.length x.a.usL.length
          omega)
       | (have hu : (BitVec.setWidth 64 (BitVec.setWidth 32
             (ws.getD ((BitVec.ofNat 64 (FnzFrame.lpsOff ws o) * 8#64).toNat / 8) 0#64))).ult
               s.regs.r13.toBitVec = true := by assumption
          have h1 : (BitVec.setWidth 64 (BitVec.setWidth 32
             (ws.getD ((BitVec.ofNat 64 (FnzFrame.lpsOff ws o) * 8#64).toNat / 8) 0#64))).toNat <
               s.regs.r13.toBitVec.toNat := by
            simp only [BitVec.ult, decide_eq_true_eq] at hu; exact hu
          show (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD
              ((BitVec.ofNat 64 (FnzFrame.lpsOff ws o) * 8#64).toNat / 8) 0#64))).toNat
              = min x.a.cvT.lps.length x.a.usL.length
          omega)
     · rw [FnzFrame.frame_rel40D hb, ← hsp]
       simp only [FnzFrame.FrameSD, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
       rw [hEnv]
       simp only [hS, hB]
       xsep hm
     all_goals exact (by decide : (1 : Nat) < 2)
  ·
     have htag : BitVec.setWidth 32 s.regs.rcx.toBitVec = 3#32 := by assumption
     have hte : tagOf (.e v) = 3 := by
       have h1 := congrArg BitVec.toNat htag
       simp only [BitVec.toNat_setWidth, hcx] at h1
       have h2 : tagOf (.e v) < 256 := by cases v <;> simp [tagOf]
       have h3 : (3#32 : BitVec 32).toNat = 3 := by decide
       omega
     obtain ⟨u, rfl⟩ : ∃ u, v = .sort u := by cases v <;> simp [tagOf] at hte <;> exact ⟨_, rfl⟩
     obtain ⟨hdl, hu32, hlo32⟩ := viewE_sort hrep.1 hvw
     have hrcxu : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat = u := by
       have h1 : (u64At x.x.img.us (r + 2)).toNat % 2 ^ 32 = (x.x.img.us.getD (r + 2) 0#32).toNat :=
         ConLecheX86.Prove.Store.u64At_low _ _
       rw [BitVec.toNat_setWidth] at hlo32
       have h2 := (x.x.img.us.getD (r + 2) 0#32).isLt
       rw [hax, BitVec.toNat_setWidth]
       omega
     xcallKX hls with (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x.x x.σ x.φ
       (⟨KLoc.env base (2 * FnzFrame.lpsOff ws o + 1), x.a.vs, x.a.cvT.lps, x.a.usL, u⟩ : ILA))
       (frame := F3)
     case hmem =>
       simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, ILA.xcells,
         KLoc.cells, emp_sepConj]
       rw [hEnv]
       simp only [hS, hB]
       xent
     case h14 => exact hS.symm
     case h15 => exact hB.symm
     case hregs =>
       refine ⟨⟨hdiaddr, by rw [h15]; exact h12, ?_, hrcxu,
         fun w hw => hdecs w (List.mem_of_mem_take hw)⟩, hdl⟩
       first
       | (have hu : (BitVec.setWidth 64 (BitVec.setWidth 32
             (ws.getD ((BitVec.ofNat 64 (FnzFrame.lpsOff ws o) * 8#64).toNat / 8) 0#64))).ult
               s.regs.r13.toBitVec = false := by assumption
          have h1 : ¬ ((BitVec.setWidth 64 (BitVec.setWidth 32
             (ws.getD ((BitVec.ofNat 64 (FnzFrame.lpsOff ws o) * 8#64).toNat / 8) 0#64))).toNat <
               s.regs.r13.toBitVec.toNat) := by
            simp only [BitVec.ult, decide_eq_false_iff_not] at hu; exact hu
          show s.regs.r13.toBitVec.toNat = min x.a.cvT.lps.length x.a.usL.length
          omega)
       | (have hu : (BitVec.setWidth 64 (BitVec.setWidth 32
             (ws.getD ((BitVec.ofNat 64 (FnzFrame.lpsOff ws o) * 8#64).toNat / 8) 0#64))).ult
               s.regs.r13.toBitVec = true := by assumption
          have h1 : (BitVec.setWidth 64 (BitVec.setWidth 32
             (ws.getD ((BitVec.ofNat 64 (FnzFrame.lpsOff ws o) * 8#64).toNat / 8) 0#64))).toNat <
               s.regs.r13.toBitVec.toNat := by
            simp only [BitVec.ult, decide_eq_true_eq] at hu; exact hu
          show (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD
              ((BitVec.ofNat 64 (FnzFrame.lpsOff ws o) * 8#64).toNat / 8) 0#64))).toNat
              = min x.a.cvT.lps.length x.a.usL.length
          omega)
     case hxi =>
       exact ⟨hksHolds' _ (Nat.min_le_left _ _), holds_mono hxi.2 (Nat.min_le_right _ _)⟩
     case hrep => exact hrep
     case hn => exact hφt
     case htop => exact hφt
     case hlo => exact hlo
     case hneed => show x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; exact hneed0
     case hacc => exact hacc
     case hxacc => exact ⟨trivial, hxacc⟩
     case harea => exact harea8
     case hal => exact hal0
     case hdf => exact hdf
     case hend =>
       intro ra' a' s' hg' hm'
       exact Runs.done (Or.inl (out_end_of' W K hg' h14 h15 hkept (end_any hm' (by xent))))
     case hret =>
       intro s1 u' σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
       obtain ⟨w1, hw1⟩ := Option.isSome_iff_exists.mp hres1.2
       obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp
         (ConLecheX86.Link.decodeL_isSome_of_view hrep1.1.wf hw1)
       have hu'32 : u' < 2 ^ 32 := (decL_bounds hrep1.1.wf hl).2
       have hrax1 : (afterCall s s1).regs.rax.toBitVec.toNat = u' := hres1.1
       have hmod : FormerNeverZero.modelFNZ K n x.a x.fe x.e x.σ
           = .ok ((ConLeche.Level.zeronessOf l).isNever, σ1) :=
         m_sort_arm (formerResSort_sort hpi hvw) hm1 hl
       simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, ILA.xcells,
         KLoc.cells, emp_sepConj]
       rw [hgeo1.2.2.1, hEnv]
       simp only [hS, hB]
       xrun hk
       refine F2.Prove.F7.wpS_callZeroness (V := ConLecheX86.F2.Prove.F7.KView.withEnv W) (F := ?F4) (by xtgt) hz
         (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x.x x.σ x.φ
           (⟨KLoc.env base (2 * FnzFrame.lpsOff ws o + 1), x.a.vs, x.a.cvT.lps, x.a.usL, u⟩ : ILA))
         x1 σ1 φ1
         (ILA.xcells ⟨KLoc.env base (2 * FnzFrame.lpsOff ws o + 1), x.a.vs, x.a.cvT.lps, x.a.usL, u⟩)
         u' l ?zmem ?z14 ?z15 ?zrdi hl hrep1.1 hlo (hacc.of_geom hgeo1) ?zarea ?zlo8 ?zal ?zdf ?zret ?zend
       case zmem =>
         simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, ILA.xcells,
           KLoc.cells, emp_sepConj]
         rw [hgeo1.2.2.1, hEnv]
         simp only [hS, hB]
         xent
       case z14 => exact hS.symm
       case z15 => exact hB.symm
       case zrdi =>
         show (BitVec.setWidth 64 (BitVec.setWidth 32 (afterCall s s1).regs.rax.toBitVec)).toNat % 2 ^ 32 = u'
         rw [zext32 hrax1 hu'32, Nat.mod_eq_of_lt hu'32]
       case zarea => exact harea8
       case zlo8 => exact hlo8
       case zal => exact hal0
       case zdf => first | rfl | exact hdf
       case zend =>
         intro ra' a' s' hg' hm'
         exact Runs.done (Or.inl (out_end_of' W K hg' h14 h15 hkept (end_any hm' (by xent))))
       case zret =>
         intro s2 hrax2
         have hrax2' : s2.regs.rax.toBitVec = BitVec.ofNat 64 (ConLecheX86.Prove.Lvl.Zeroness.zclass l) :=
           hrax2
         simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, ILA.xcells,
           KLoc.cells, emp_sepConj]
         rw [hgeo1.2.2.1, hEnv]
         simp only [hS, hB]
         xrun hk
         all_goals try (first
           | exact hrok48.sub 8 8 (by omega)
           | exact hrok48.sub 16 8 (by omega)
           | exact hrok48.sub 24 8 (by omega)
           | exact hrok48.sub 32 8 (by omega)
           | exact hrok48.sub 40 8 (by omega))
         ·
           have hflag : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
           have hnev : (ConLeche.Level.zeronessOf l).isNever = false := by
             cases hbn : (ConLeche.Level.zeronessOf l).isNever with
             | false => rfl
             | true =>
               exfalso
               have he := (low32_zclass_eq_zero_iff l).mpr hbn
               rw [hrax2', he] at hflag
               exact absurd hflag (by decide)
           xend
           refine ret_out40 W K (ConLeche.Level.zeronessOf l).isNever σ1 x1 φ1 hb hlo1 rfl rfl
             ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ⟨hmod, ?_, hrep1, hgeo1, hext1, hφ1, hext1_pk⟩ hm ?_
           · rw [hnev]; rfl
           · simp only [KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, KLoc.cells]
             rw [hgeo1.2.2.1, hEnv]
             simp only [hS, hB]
             xent
         ·
           have hflag : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
           have hnev : (ConLeche.Level.zeronessOf l).isNever = true :=
             (low32_zclass_eq_zero_iff l).mp (by rw [← hrax2']; exact hflag)
           xend
           refine ret_out40 W K (ConLeche.Level.zeronessOf l).isNever σ1 x1 φ1 hb hlo1 rfl rfl
             ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ⟨hmod, ?_, hrep1, hgeo1, hext1, hφ1, hext1_pk⟩ hm ?_
           · rw [hnev]; rfl
           · simp only [KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, KLoc.cells]
             rw [hgeo1.2.2.1, hEnv]
             simp only [hS, hB]
             xent

end Proof

end ConLecheX86.F2.Prove.F7.FnzArms
