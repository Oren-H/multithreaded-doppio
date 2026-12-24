import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Prove.F7.M2c.ReadA
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.M2c.Code
import ConLecheX86.F2.Prove.F7.M2c.Cuts
import ConLecheX86.F2.Prove.F7.M2c.FactsA
import ConLecheX86.F2.Prove.F7.M2c.ModelA
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.M2c.RegionA
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.M2c

open ConLecheX86.F2.Prove.F7.M2c.RdA
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.M2c

set_option hygiene false in
/-- The memory of a cut from the region's frame (`hm`): the frame words, the registers of the entry. -/
macro "memA" : tactic => `(tactic| (
    simp only [MemF, Fr, Saved, LocCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, fb]
    rw [← hst, hS']
    xnormt
    xsep hm))

section Regions

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The entry's facts of `Com`. -/
def EntryOK (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MTA) (t : MachineData) : Prop :=
  t.regs.r14.toBitVec = y.S ∧ t.regs.r15.toBitVec = y.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  StackArea y.lo t.regs.rsp.toBitVec ∧ y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧
  y.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ y.φ ≤ n ∧ y.φ ≤ fuelTop ∧
  ConLecheX86.F2.Prove.F7.MTA.regs y.σ y.a t ∧ ConLecheX86.F2.Prove.F7.MTA.xi W y.a y.x ∧ KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe y.x y.σ ∧
  KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B y.x

theorem com_mk {n : Nat} {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MTA} {t : MachineData} {σ : RState}
    {x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {φ : Nat} {rest : RM MajorViewH} {s : MachineData} (hE : EntryOK W n y t)
    (hbp : s.regs.rbp.toBitVec = fb t) (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hdf : s.df = false) (hkept : Kept t s)
    (hmod : majorToCtorHF2 y.fe y.e (K y.fe n y.e) y.a.d y.a.c y.a.isK y.a.rules y.a.m y.σ = rest σ)
    (hrep : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x σ) (hgeo : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x) (hext : y.σ.store.Ext σ.store)
    (hφ : φ ≤ y.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ.store y.x.img x.img) : Com W K n y t σ x φ rest s := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := hE
  exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, hbp, h14, h15, hdf, hkept, hmod, hrep, hgeo, hext, hφ, hext_pk⟩

theorem zx64 {n : Nat} (h : n < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- The η rescue does not apply: stuck. -/
theorem etaOr_none {fe : EnvV} {k : KnotH} {d : Nat} {major ctor : Handle} {cvj : CValH}
    {T : Handle} {cvT : CValH} {caps : IndCapsH} {tb? : Option ProjTableH}
    (h : etaRescueTableH tb? ctor cvj cvT caps = none) :
    etaOr fe k d major ctor cvj T cvT caps tb? = pure (.stuck major) := by
  unfold etaOr; rw [h]

/-! ### The η tests (`etaRescueTableH`) one by one -/

theorem eta_none_eta {tbl : ProjTableH} {c : Handle} {cvj cvT : CValH} {caps : IndCapsH}
    (h : caps.eta = false) : etaRescueTableH (some tbl) c cvj cvT caps = none := by
  simp [etaRescueTableH, h]

theorem eta_none_ctor {tbl : ProjTableH} {c : Handle} {cvj cvT : CValH} {caps : IndCapsH}
    (h : tbl.ctor ≠ c) : etaRescueTableH (some tbl) c cvj cvT caps = none := by
  simp [etaRescueTableH, h]

theorem eta_none_lps {tbl : ProjTableH} {c : Handle} {cvj cvT : CValH} {caps : IndCapsH}
    (h : cvj.lps ≠ cvT.lps) : etaRescueTableH (some tbl) c cvj cvT caps = none := by
  simp [etaRescueTableH, h]

theorem zx_eq {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : BitVec.setWidth 64 (BitVec.ofNat 32 a) = BitVec.setWidth 64 (BitVec.ofNat 32 b)) : a = b := by
  rw [zx64 ha, zx64 hb] at h
  exact ofNat_eq_lit h (Nat.lt_trans ha (by decide)) (Nat.lt_trans hb (by decide))

/-- `lea (%b,%r,8)` of a zero-extended u32 offset. -/
theorem lea8 (b : BitVec 64) {v : Nat} (hv : v < 2 ^ 32) :
    b + BitVec.setWidth 64 (BitVec.ofNat 32 v) * 8#64 = b + BitVec.ofNat 64 (8 * v) := by
  rw [zx64 hv]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem zx_toNat {a : Nat} (ha : a < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 a)).toNat = a := by
  rw [zx64 ha, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans ha (by decide))

set_option hygiene false in
macro "stuckA " hn:term : tactic => `(tactic| (
    xcut (.stuck y.σ x1 φ3)
    case pre =>
      refine ⟨com_mk W K hE hbp hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 rfl hkept ?_ hrep1 hgeo1 hext1 hφ3' hext1_pk,
        hregs.2.2.2.2.1⟩
      rw [hrl, hisK, hmod0, hft4]; exact congrFun (etaOr_none $hn) y.σ
    case mem =>
      refine ⟨{ l0 with
        w0 := s.regs.rdi.toBitVec, w8 := s.regs.rsi.toBitVec, w16 := s.regs.rdx.toBitVec,
        w24 := s.regs.rcx.toBitVec, w32 := s2.regs.rax.toBitVec, w40 := s2.regs.rdx.toBitVec,
        w48 := s3.regs.rax.toBitVec, w56 := s3.regs.rdx.toBitVec, w72 := s4.regs.rax.toBitVec,
        w80 := BitVec.setWidth 64 (BitVec.ofNat 32 rl.ctor),
        w88 := BitVec.setWidth 64 (BitVec.ofNat 32 T),
        w96 := BitVec.setWidth 64 (BitVec.ofNat 32 cnP), w104 := 0#64 }, by rw [← hst], ?_⟩
      memA
    case meas => simp [rank]))

set_option maxHeartbeats 8000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.M2c.Code.code_major_to_ctor k) (n nc : Nat) (hnc : nc ≤ 65536)
    (hcv : (ctorViewK W nc).Meets 0 (Kraken.Labels.label! "ctor_view"))
    (hf : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hft : ConLecheX86.F2.Prove.Env.envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table"))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MTA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts W K n y R ra t).Region ((majorToCtorC W K n).Outcome 0 y R ra t) .entry := by
  xenter hk
  obtain ⟨hst, hsp, hsaved, hdf, hkept, hal, ⟨⟨h14, h15, hregs, hrep, hφn, hφt, hlo, -⟩, hxi⟩, ⟨hacc, -, harea⟩⟩ :=
    hpre
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  simp only [KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
  rw [← h14, ← hsp]
  bv_hiddenK (xstep 3)
  all_goals bv_pruneK
  case ht =>
    xend
    exact mtc_out_end W K ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (end_anyA hm (by xent))
  case h.hf =>
    rename_i hguard
    have hlim : y.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hguard; exact hguard
    have h168 : y.lo.toNat + 168 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; omega
    have hE : EntryOK W n y t := by
      have hr : ConLecheX86.F2.Prove.F7.MTA.regs y.σ y.a t := by unfold ConLecheX86.F2.Prove.F7.MTA.regs at hregs ⊢; rw [← hst]; exact hregs
      unfold EntryOK; rw [← hst]
      exact ⟨h14, h15, hal, harea, hlo, hlim, hφn, hφt, hr, hxi, hrep, hacc⟩
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 168) (by omega)
    rw [frame_split h168, region136_eq]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine wpS_sepExists fun l0 => ?_
    simp only [LocCells]
    xrunH hk
    have hS' : y.S = s.regs.r14.toBitVec := h14.symm
    have hm32 : y.a.m < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hregs.2.2.2.2.1
    have hal0 : (s.regs.rsp.toBitVec - 168#64).toNat % 16 = 0 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hr168 : (s.regs.rsp.toBitVec - 168#64).toNat = s.regs.rsp.toBitVec.toNat - 168 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 168#64 - 8#64) := by
      have := harea.below (n := 176) (by unfold cStackSlack at hlo; omega)
      rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 176 = s.regs.rsp.toBitVec - 168#64 - 8#64 by bv_omega] at this
    xcallKX2 hcv with (nx y y.x y.σ y.φ (⟨y.a.m, y.a.en⟩ : CVA)) (frame := F1)
    case hmem =>
      simp only [KAt, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
      simp only [hS']
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs =>
      refine ⟨?_, hregs.2.2.2.2.1⟩
      show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat = y.a.m
      exact zext32A hregs.2.2.1 hm32
    case hxi => exact hxi.1
    case hrep => exact hrep
    case hn => exact hφt
    case htop => exact hφt
    case hlo => exact hlo
    case hneed =>
      show y.lo.toNat + nc + 8 ≤ (s.regs.rsp.toBitVec - 168#64).toNat
      unfold cStackSlack at hlo; omega
    case hacc => exact hacc
    case hxacc => trivial
    case harea => exact harea8
    case hal => exact hal0
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (mtc_out_end_of W K (st := s') hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
        (end_anyA hm' (by xent))))
    case hret =>
      intro s1 v σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      obtain ⟨v, en1⟩ := v
      obtain ⟨hcv1, rfl⟩ := withEn_ok.mp hm1
      have hσ1 : σ1 = y.σ := ctorView_pure hcv1
      subst hσ1
      simp only [KAt, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
      simp only [hS']
      bv_hiddenK (xstep 3)
      all_goals bv_pruneK
      case ht =>
        rename_i hrdx
        have hv : v.isCtor = true := by
          cases v
          · rfl
          · exfalso
            have h0 : s1.regs.rdx.toBitVec = 0#64 := hres1.2.2
            rw [h0] at hrdx; exact absurd hrdx (by decide)
        xcut (.ret v y.σ x1 φ1)
        case pre =>
          refine ⟨com_mk W K hE ?_ ?_ ?_ rfl hkept (mtc_ctor hcv1 hv) hrep1 hgeo1 hext1 hφ1 hext1_pk, hres1⟩
          · show s.regs.rsp.toBitVec - 168#64 = t.regs.rsp.toBitVec - 168#64; rw [hsp]
          · exact hsaved.2.2.2.2.1
          · exact hsaved.2.2.2.2.2
        case mem =>
          refine ⟨{ l0 with
            w0 := s.regs.rdi.toBitVec, w8 := s.regs.rsi.toBitVec, w16 := s.regs.rdx.toBitVec,
            w24 := s.regs.rcx.toBitVec }, ?_⟩
          simp only [MemF, Fr, Saved, LocCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, fb]
          rw [← hst, hS']
          xnormt
          xsep hm
        case meas => simp [rank]
      rename_i hrdx
      have hv : v.isCtor = false := by
        cases v
        · exfalso
          have hc := hres1.2.2.1
          simp only [nx] at hc
          rw [hxi.1] at hc
          exact ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero hrep.2.2.1.1 hc hrdx
        · rfl
      obtain ⟨wsR, limR, oR, hRR, hcR, hlimR, hwR, hgR0, hgR, hER⟩ := crec_split hxi.2 hrep.2.2.1.1 hacc.2.2.1
      have hRdi : s.regs.rdi.toBitVec = y.a.base + BitVec.ofNat 64 (8 * oR) := by rw [hregs.1, hRR]
      have hoR := hcR.1
      refine wpS_rd (rd_fld (j := 4) (b := 0) (c := 32) (w := .W32)
        (kcells_env W (x := x1) (S := s.regs.r14.toBitVec) (B := y.B) (by xent)
          (by rw [hgeo1.2.2.1]; exact hER _)) hRdi rfl (by decide) (by omega)) (fun hr1 => ?_)
      have ha1 : RdOK (s.regs.rdi.toBitVec + BitVec.ofNat 64 32) 4 := rdok_fld hwR hRdi (by omega) (by omega)
      simp only [Nat.mul_zero, Width.bits] at hr1
      have hK := hcR.2.2.2.2
      have hlen : Store.fld (wsR.getD (oR + 4) 0#64) 0 32 = y.a.rules.length := hK.2.2.2.2.1
      have hbp : s.regs.rsp.toBitVec - 168#64 = t.regs.rsp.toBitVec - 168#64 := by rw [hsp]
      bv_hiddenK (xstep 2)
      all_goals bv_pruneK
      case ht =>
        rename_i hne
        have hne1 : y.a.rules.length ≠ 1 := by
          rw [← hlen]; exact ofNat_ne_lit (n := 32) hne (ConLecheX86.F2.Prove.F7.M2c.RdA.fld_lt _ _ _) (by decide)
        have hr : ∀ rl, y.a.rules ≠ [rl] := by intro rl h; rw [h] at hne1; exact hne1 rfl
        xcut (.stuck y.σ x1 φ1)
        case pre =>
          exact ⟨com_mk W K hE hbp hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 rfl hkept (mtc_rules hcv1 hv hr) hrep1 hgeo1
            hext1 hφ1 hext1_pk, hregs.2.2.2.2.1⟩
        case mem =>
          refine ⟨{ l0 with
            w0 := s.regs.rdi.toBitVec, w8 := s.regs.rsi.toBitVec, w16 := s.regs.rdx.toBitVec,
            w24 := s.regs.rcx.toBitVec }, by rw [← hst], ?_⟩
          memA
        case meas => simp [rank]
      rename_i heq1
      have hone : y.a.rules.length = 1 := by
        rw [← hlen]; exact ofNat_eq_lit (n := 32) heq1 (ConLecheX86.F2.Prove.F7.M2c.RdA.fld_lt _ _ _) (by decide)
      obtain ⟨rl, hrl⟩ : ∃ rl, y.a.rules = [rl] := by
        match h : y.a.rules, hone with
        | [rl], _ => exact ⟨rl, rfl⟩
      refine wpS_rd (rd_fld (j := 4) (b := 4) (c := 36) (w := .W32)
        (kcells_env W (x := x1) (S := s.regs.r14.toBitVec) (B := y.B) (by xent)
          (by rw [hgeo1.2.2.1]; exact hER _)) hRdi rfl (by decide) (by omega)) (fun hr2 => ?_)
      have ha2 : RdOK (s.regs.rdi.toBitVec + BitVec.ofNat 64 36) 4 := rdok_fld hwR hRdi (by omega) (by omega)
      simp only [Width.bits] at hr2
      have hrule : RuleAt wsR limR (Store.fld (wsR.getD (oR + 4) 0#64) 32 32) rl := by
        have h := hK.2.2.2.2.2 0 (by rw [hrl]; exact Nat.zero_lt_one)
        simp only [hrl, List.getElem_cons_zero, Nat.mul_zero, Nat.add_zero] at h
        exact h
      have hro := ConLecheX86.F2.Prove.F7.M2c.RdA.fld_lt (wsR.getD (oR + 4) 0#64) 32 32
      have hrc : s.regs.rsi.toBitVec +
          BitVec.setWidth 64 (BitVec.ofNat 32 (Store.fld (wsR.getD (oR + 4) 0#64) 32 32)) * 8#64 =
          y.a.base + BitVec.ofNat 64 (8 * Store.fld (wsR.getD (oR + 4) 0#64) 32 32) := by
        rw [hregs.2.1]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      refine wpS_rd (rd_fld0 (w := .W32)
        (kcells_env W (x := x1) (S := s.regs.r14.toBitVec) (B := y.B) (by xent)
          (by rw [hgeo1.2.2.1]; exact hER _)) hrc (by have := hrule.1; omega) (by decide)) (fun hr3 => ?_)
      have ha3 := rdok_fld0 (n := 4) hwR hrc (by have := hrule.1; omega) (by omega)
      simp only [Width.bits] at hr3
      have hctor : Store.fld (wsR.getD (Store.fld (wsR.getD (oR + 4) 0#64) 32 32) 0#64) 0 32 = rl.ctor := hrule.2.1
      rw [hctor] at hr3
      have hc32 : rl.ctor < 2 ^ 32 := by rw [← hctor]; exact ConLecheX86.F2.Prove.F7.M2c.RdA.fld_lt _ _ _
      xrunH hk
      have hacc1 : KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x1 := hacc.of_geom hgeo1
      have hnm1 : ∃ v, y.σ.store.node? rl.ctor = some (.n v) :=
        hregs.2.2.2.2.2 rl (by rw [hrl]; exact List.mem_singleton.mpr rfl)
      have hφ1' : φ1 < 2 ^ 64 := by unfold fuelTop at hφt; simp only [nx] at hφ1; omega
      refine wpS_callEnvFind W (F := ?F2) (by xtgt) hf y x1 y.σ φ1 emp rl.ctor ?hmem2 h14 h15 ?hrdi2 hnm1
        hrep1 hφ1' hacc1 harea8 ?hlo82 hal0 rfl ?hret2 ?hend2
      case hmem2 =>
        simp only [KAt, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
        simp only [hS']
        xent
      case hrdi2 =>
        show (BitVec.setWidth 64 (BitVec.ofNat 32 rl.ctor)).toNat = rl.ctor
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc32]
        exact Nat.mod_eq_of_lt (Nat.lt_trans hc32 (by decide))
      case hlo82 => show y.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 168#64).toNat; unfold cStackSlack at hlo; omega
      case hend2 =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (mtc_out_end_of W K (st := s') hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
          (end_anyA hm' (by xent))))
      case hret2 =>
        intro s2 φ2 hφ2 hans2 hdi2 h92 h102 h112
        simp only [KAt, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
        simp only [hS']
        unfold FindAns at hans2
        cases hf2 : y.fe.findV y.σ.store rl.ctor with
        | none =>
          simp only [hf2] at hans2
          have hrax2 : s2.regs.rax.toBitVec = 0#64 := hans2.1
          bv_hiddenK (xstep 2)
          all_goals bv_pruneK
          all_goals try (have hz : (s2.regs.rax.toBitVec == 0#64) = false := by assumption
                         rw [hrax2] at hz
                         exact absurd hz (by decide))
          have hnf : ∀ cvj cnP cnF T, y.fe.findV y.σ.store rl.ctor ≠ some (.ctorInfo cvj cnP cnF T) := by
            intro cvj cnP cnF T h; rw [hf2] at h; cases h
          xcut (.stuck y.σ x1 φ2)
          case pre =>
            exact ⟨com_mk W K hE hbp hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 rfl hkept
              (by rw [hrl]; exact mtc_noCtor hcv1 hv hnf) hrep1 hgeo1 hext1 (by simp only [nx] at hφ1; omega) hext1_pk,
              hregs.2.2.2.2.1⟩
          case mem =>
            refine ⟨{ l0 with
              w0 := s.regs.rdi.toBitVec, w8 := s.regs.rsi.toBitVec, w16 := s.regs.rdx.toBitVec,
              w24 := s.regs.rcx.toBitVec, w80 := BitVec.setWidth 64 (BitVec.ofNat 32 rl.ctor) }, by rw [← hst], ?_⟩
            memA
          case meas => simp [rank]
        | some c =>
          simp only [hf2] at hans2
          have hans2' : CRecAt x1.env c s2.regs.rax.toBitVec s2.regs.rdx.toBitVec := hans2
          have hne2 := ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero hrep1.2.2.1.1 hans2'
          bv_hiddenK (xstep 2)
          all_goals bv_pruneK
          all_goals try (have hz : s2.regs.rax.toBitVec = 0#64 := by assumption
                         exact absurd hz hne2)
          obtain ⟨wsC, limC, oC, hRC, hcC, hlimC, hwC, hgC0, hgC, hEC, hLC⟩ :=
            crec_split2 hans2' hrep1.2.2.1.1 hacc1.2.2.1
          have hoC := hcC.1
          refine wpS_rd (rd_fld0 (w := .W8) (kcells_env W (x := x1) (S := s.regs.r14.toBitVec) (B := y.B)
            (by xent) (hEC _)) hRC (by omega) (by decide)) (fun hr4 => ?_)
          have ha4 : RdOK s2.regs.rax.toBitVec 1 := rdok_fld0 hwC hRC (by omega) (by omega)
          have hφ2' : φ2 ≤ y.φ := by simp only [nx] at hφ1; omega
          bv_hiddenK (xstep 4)
          all_goals bv_pruneK
          case ht =>
            rename_i hk5
            have hne5 : kindOf wsC oC ≠ 5 := by
              unfold kindOf; exact ofNat_ne_lit (n := 8) hk5 (ConLecheX86.F2.Prove.F7.M2c.RdA.fld_lt _ _ _) (by decide)
            have hnf : ∀ cvj cnP cnF T, y.fe.findV y.σ.store rl.ctor ≠ some (.ctorInfo cvj cnP cnF T) := by
              intro cvj cnP cnF T h; rw [hf2] at h; cases h; exact hne5 hcC.kind
            xcut (.stuck y.σ x1 φ2)
            case pre =>
              exact ⟨com_mk W K hE hbp hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 rfl hkept
                (by rw [hrl]; exact mtc_noCtor hcv1 hv hnf) hrep1 hgeo1 hext1 hφ2' hext1_pk, hregs.2.2.2.2.1⟩
            case mem =>
              refine ⟨{ l0 with
                w0 := s.regs.rdi.toBitVec, w8 := s.regs.rsi.toBitVec, w16 := s.regs.rdx.toBitVec,
                w24 := s.regs.rcx.toBitVec, w80 := BitVec.setWidth 64 (BitVec.ofNat 32 rl.ctor) },
                by rw [← hst], ?_⟩
              memA
            case meas => simp [rank]
          rename_i hk5
          have hk5' : kindOf wsC oC = 5 := by
            unfold kindOf; exact ofNat_eq_lit (n := 8) hk5 (ConLecheX86.F2.Prove.F7.M2c.RdA.fld_lt _ _ _) (by decide)
          obtain ⟨cvj, cnP, cnF, T, rfl⟩ := ckOf_eq_ctor.mp (hcC.kind.symm.trans hk5')
          have hKC := hcC.2.2.2.2
          refine wpS_rd (rd_fld (j := 3) (b := 0) (c := 24) (w := .W32) (kcells_env W (x := x1)
            (S := s.regs.r14.toBitVec) (B := y.B) (by xent) (hEC _)) hRC rfl (by decide) (by omega))
            (fun hr5 => ?_)
          have ha5 : RdOK (s2.regs.rax.toBitVec + BitVec.ofNat 64 24) 4 := rdok_fld hwC hRC (by omega) (by omega)
          have hnp : Store.fld (wsC.getD (oC + 3) 0#64) 0 32 = cnP := hKC.2.2.1
          simp only [Width.bits, Nat.mul_zero] at hr5
          rw [hnp] at hr5
          bv_hiddenK (xstep 2)
          all_goals bv_pruneK
          refine wpS_rd (rd_fld (j := 2) (b := 4) (c := 20) (w := .W32) (kcells_env W (x := x1)
            (S := s.regs.r14.toBitVec) (B := y.B) (by xent) (hEC _)) hRC rfl (by decide) (by omega))
            (fun hr6 => ?_)
          have ha6 : RdOK (s2.regs.rax.toBitVec + BitVec.ofNat 64 20) 4 := rdok_fld hwC hRC (by omega) (by omega)
          simp only [Width.bits] at hr6
          have hind : Store.fld (wsC.getD (oC + 2) 0#64) 32 32 = T := hKC.2.1
          simp only [show 8 * 4 = 32 from rfl, hind] at hr6
          have hT32 : T < 2 ^ 32 := by rw [← hind]; exact ConLecheX86.F2.Prove.F7.M2c.RdA.fld_lt _ _ _
          have hp32 : cnP < 2 ^ 32 := by rw [← hnp]; exact ConLecheX86.F2.Prove.F7.M2c.RdA.fld_lt _ _ _
          xrunH hk
          have hnmT : ∃ v, y.σ.store.node? T = some (.n v) := hrep1.2.2.1.2.find hf2
          have hφ2'' : φ2 < 2 ^ 64 := by unfold fuelTop at hφt; omega
          refine wpS_callEnvFind W (F := ?F3) (by xtgt) hf y x1 y.σ φ2 emp T ?hmem3 h14 h15 ?hrdi3 hnmT
            hrep1 hφ2'' hacc1 harea8 ?hlo83 hal0 rfl ?hret3 ?hend3
          case hmem3 =>
            simp only [KAt, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
            simp only [hS']
            xent
          case hrdi3 =>
            show (BitVec.setWidth 64 (BitVec.ofNat 32 T)).toNat = T
            rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hT32]
            exact Nat.mod_eq_of_lt (Nat.lt_trans hT32 (by decide))
          case hlo83 =>
            show y.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 168#64).toNat; unfold cStackSlack at hlo; omega
          case hend3 =>
            intro ra' a' s' hg' hm'
            exact Runs.done (Or.inl (mtc_out_end_of W K (st := s') hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
              (end_anyA hm' (by xent))))
          case hret3 =>
            intro s3 φ3 hφ3 hans3 hdi3 h93 h103 h113
            simp only [KAt, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
            simp only [hS']
            have hφ3' : φ3 ≤ y.φ := by omega
            unfold FindAns at hans3
            cases hf3 : y.fe.findV y.σ.store T with
            | none =>
              simp only [hf3] at hans3
              have hrax3 : s3.regs.rax.toBitVec = 0#64 := hans3.1
              bv_hiddenK (xstep 2)
              all_goals bv_pruneK
              all_goals try (have hz : (s3.regs.rax.toBitVec == 0#64) = false := by assumption
                             rw [hrax3] at hz
                             exact absurd hz (by decide))
              have hni : ∀ cvT caps, y.fe.findV y.σ.store T ≠ some (.indInfo cvT caps) := by
                intro cvT caps h; rw [hf3] at h; cases h
              xcut (.stuck y.σ x1 φ3)
              case pre =>
                exact ⟨com_mk W K hE hbp hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 rfl hkept
                  (by rw [hrl]; exact mtc_noInd hcv1 hv hf2 hni) hrep1 hgeo1 hext1 hφ3' hext1_pk, hregs.2.2.2.2.1⟩
              case mem =>
                refine ⟨{ l0 with
                  w0 := s.regs.rdi.toBitVec, w8 := s.regs.rsi.toBitVec, w16 := s.regs.rdx.toBitVec,
                  w24 := s.regs.rcx.toBitVec, w32 := s2.regs.rax.toBitVec, w40 := s2.regs.rdx.toBitVec,
                  w80 := BitVec.setWidth 64 (BitVec.ofNat 32 rl.ctor), w88 := BitVec.setWidth 64 (BitVec.ofNat 32 T),
                  w96 := BitVec.setWidth 64 (BitVec.ofNat 32 cnP) }, by rw [← hst], ?_⟩
                memA
              case meas => simp [rank]
            | some c' =>
              simp only [hf3] at hans3
              have hans3' : CRecAt x1.env c' s3.regs.rax.toBitVec s3.regs.rdx.toBitVec := hans3
              have hne3 := ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero hrep1.2.2.1.1 hans3'
              bv_hiddenK (xstep 2)
              all_goals bv_pruneK
              all_goals try (have hz : s3.regs.rax.toBitVec = 0#64 := by assumption
                             exact absurd hz hne3)
              obtain ⟨wsT, limT, oT, hRT, hcT, hlimT, hwT, hgT0, hgT, hET, hLT⟩ :=
                crec_split2 hans3' hrep1.2.2.1.1 hacc1.2.2.1
              have hoT := hcT.1
              refine wpS_rd (rd_fld0 (w := .W8) (kcells_env W (x := x1) (S := s.regs.r14.toBitVec) (B := y.B)
                (by xent) (hET _)) hRT (by omega) (by decide)) (fun hr7 => ?_)
              have ha7 : RdOK s3.regs.rax.toBitVec 1 := rdok_fld0 hwT hRT (by omega) (by omega)
              bv_hiddenK (xstep 7)
              all_goals bv_pruneK
              case ht =>
                rename_i hk4
                have hne4 : kindOf wsT oT ≠ 4 := by
                  unfold kindOf; exact ofNat_ne_lit (n := 8) hk4 (ConLecheX86.F2.Prove.F7.M2c.RdA.fld_lt _ _ _) (by decide)
                have hni : ∀ cvT caps, y.fe.findV y.σ.store T ≠ some (.indInfo cvT caps) := by
                  intro cvT caps h; rw [hf3] at h; cases h; exact hne4 hcT.kind
                xcut (.stuck y.σ x1 φ3)
                case pre =>
                  exact ⟨com_mk W K hE hbp hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 rfl hkept
                    (by rw [hrl]; exact mtc_noInd hcv1 hv hf2 hni) hrep1 hgeo1 hext1 hφ3' hext1_pk, hregs.2.2.2.2.1⟩
                case mem =>
                  refine ⟨{ l0 with
                    w0 := s.regs.rdi.toBitVec, w8 := s.regs.rsi.toBitVec, w16 := s.regs.rdx.toBitVec,
                    w24 := s.regs.rcx.toBitVec, w32 := s2.regs.rax.toBitVec, w40 := s2.regs.rdx.toBitVec,
                    w80 := BitVec.setWidth 64 (BitVec.ofNat 32 rl.ctor),
                    w88 := BitVec.setWidth 64 (BitVec.ofNat 32 T),
                    w96 := BitVec.setWidth 64 (BitVec.ofNat 32 cnP) }, by rw [← hst], ?_⟩
                  memA
                case meas => simp [rank]
              rename_i hk4
              have hk4' : kindOf wsT oT = 4 := by
                unfold kindOf; exact ofNat_eq_lit (n := 8) hk4 (ConLecheX86.F2.Prove.F7.M2c.RdA.fld_lt _ _ _) (by decide)
              obtain ⟨cvT, caps, rfl⟩ := ckOf_eq_ind.mp (hcT.kind.symm.trans hk4')
              refine wpS_rd (rd_fld0 (w := .W32) (kcells_env W (x := x1) (S := s.regs.r14.toBitVec) (B := y.B)
                (by xent) (by rw [hgeo1.2.2.1]; exact hER _)) hRdi (by omega) (by decide)) (fun hr8 => ?_)
              have ha8 : RdOK s.regs.rdi.toBitVec 4 := rdok_fld0 hwR hRdi (by omega) (by omega)
              simp only [Width.bits] at hr8
              have hf2' : y.fe.findV y.σ.store rl.ctor = some (.ctorInfo cvj cnP cnF T) := hf2
              have hG : ConLecheX86.F2.Prove.F7.M2c.G1.ok W y ⟨rl, cvj, cnP, cnF, T, cvT, caps, s2.regs.rax.toBitVec, s2.regs.rdx.toBitVec,
                  s3.regs.rax.toBitVec, s3.regs.rdx.toBitVec, 0#64⟩ :=
                ⟨hrl, by rw [← hgeo1.2.2.1]; exact hans2', by rw [← hgeo1.2.2.1]; exact hans3', hf2', hf3, hc32,
                  hT32, hp32, hnm1, hnmT⟩
              xrunH hk
              case ht =>
                rename_i hb8
                have hisK : y.a.isK = true := bit8_ne0 hK.2.1 (by rw [← ofNat_fld0]; exact hb8)
                xcut (.tmaj y.σ x1 φ3 ⟨rl, cvj, cnP, cnF, T, cvT, caps, s2.regs.rax.toBitVec, s2.regs.rdx.toBitVec,
                  s3.regs.rax.toBitVec, s3.regs.rdx.toBitVec, 0#64⟩ 0 none)
                case pre =>
                  refine ⟨com_mk W K hE hbp hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 rfl hkept ?_ hrep1 hgeo1 hext1 hφ3' hext1_pk,
                    hG, hbp, Or.inl ⟨rfl, hisK, rfl⟩⟩
                  rw [hrl, hisK, mtc_K hcv1 hv hf2' hf3]
                  rfl
                case mem =>
                  refine ⟨{ l0 with
                    w0 := s.regs.rdi.toBitVec, w8 := s.regs.rsi.toBitVec, w16 := s.regs.rdx.toBitVec,
                    w24 := s.regs.rcx.toBitVec, w32 := s2.regs.rax.toBitVec, w40 := s2.regs.rdx.toBitVec,
                    w48 := s3.regs.rax.toBitVec, w56 := s3.regs.rdx.toBitVec, w72 := 0#64,
                    w80 := BitVec.setWidth 64 (BitVec.ofNat 32 rl.ctor),
                    w88 := BitVec.setWidth 64 (BitVec.ofNat 32 T),
                    w96 := BitVec.setWidth 64 (BitVec.ofNat 32 cnP), w104 := 0#64 },
                    by simp only [LocArgs]; rw [← hst]; exact ⟨rfl, rfl, rfl, rfl⟩,
                    ⟨rfl, rfl, rfl, rfl, rfl, zx64 hc32, zx64 hT32, zx64 hp32⟩, rfl, ?_⟩
                  memA
                case meas => simp [rank]
              rename_i hb8
              have hisK : y.a.isK = false := bit8_eq0 hK.2.1 (by rw [← ofNat_fld0]; exact hb8)
              have hmod0 := mtc_notK (e := y.e) (k := K y.fe n y.e) (d := y.a.d) (c := y.a.c) hcv1 hv hf2' hf3
              refine wpS_callEnvFindTable W (F := ?F4) (by xtgt) hft y x1 y.σ φ3 emp T ?hmem4 h14 h15 ?hrdi4 hnmT
                hrep1 hacc1 harea8 ?hlo84 hal0 rfl ?hret4
              case hmem4 =>
                simp only [KAt, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
                simp only [hS']
                xent
              case hrdi4 =>
                show (BitVec.setWidth 64 (BitVec.ofNat 32 T)).toNat = T
                rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hT32]
                exact Nat.mod_eq_of_lt (Nat.lt_trans hT32 (by decide))
              case hlo84 =>
                show y.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 168#64).toNat; unfold cStackSlack at hlo; omega
              case hret4 =>
                intro s4 hans4
                simp only [KAt, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
                simp only [hS']
                unfold TableAns at hans4
                cases hft4 : y.fe.findTableV y.σ.store T with
                | none =>
                  simp only [hft4] at hans4
                  have hrax4 : s4.regs.rax.toBitVec = 0#64 := hans4.1
                  bv_hiddenK (xstep 4)
                  all_goals bv_pruneK
                  all_goals try (have hz : (s4.regs.rax.toBitVec == 0#64) = false := by assumption
                                 rw [hrax4] at hz
                                 exact absurd hz (by decide))
                  stuckA rfl
                | some tbl =>
                  simp only [hft4] at hans4
                  have hTA : TableAt x1.env tbl s4.regs.rax.toBitVec s4.regs.rdx.toBitVec
                      s4.regs.rcx.toBitVec := hans4.1
                  have hne4 := ConLecheX86.F2.Prove.Env.TableAt.rax_ne_zero hrep1.2.2.1.1 hTA
                  bv_hiddenK (xstep 4)
                  all_goals bv_pruneK
                  all_goals try (have hz : s4.regs.rax.toBitVec = 0#64 := by assumption
                                 exact absurd hz hne4)
                  refine wpS_rd (rd_fld0 (w := .W32) (kcells_env W (x := x1) (S := s.regs.r14.toBitVec)
                    (B := y.B) (by xent) (hET _)) hRT (by omega) (by decide)) (fun hr11 => ?_)
                  have ha11 : RdOK s3.regs.rax.toBitVec 4 := rdok_fld0 hwT hRT (by omega) (by omega)
                  bv_hiddenK (xstep 2)
                  all_goals bv_pruneK
                  case ht =>
                    rename_i hb16
                    have heta : caps.eta = false :=
                      bit16_eq0 hcT.2.2.2.2.2.1 (by rw [← ofNat_fld0]; exact hb16)
                    stuckA (eta_none_eta heta)
                  rename_i hb16
                  have heta : caps.eta = true := bit16_ne0 hcT.2.2.2.2.2.1 (by rw [← ofNat_fld0]; exact hb16)
                  obtain ⟨hwE, hgE0, hgE, hetE, hEE⟩ := env_eb hrep1.2.2.1.1 hacc1.2.2.1
                  obtain ⟨oI, pI, cI, -, -, hraxI, -, -, -, -, -, hpI, htabI⟩ := id hTA
                  have hctT : tbl.ctor = Store.fld (x1.env.ews.getD pI 0#64) 0 32 := by rw [← htabI]; rfl
                  have hpI' : pI + 1 ≤ x1.env.ews.length := by unfold tableWords at hpI; omega
                  refine wpS_rd (rd_fld0 (w := .W32) (kcells_env W (x := x1) (S := s.regs.r14.toBitVec)
                    (B := y.B) (by xent) (hEE _)) hraxI (by omega) (by decide)) (fun hr12 => ?_)
                  have ha12 : RdOK s4.regs.rax.toBitVec 4 := rdok_fld0 hwE hraxI (by omega) (by omega)
                  bv_hiddenK (xstep 4)
                  all_goals bv_pruneK
                  case ht =>
                    rename_i hcq
                    have hcne : tbl.ctor ≠ rl.ctor := by
                      first
                        | (intro e; rw [hctT] at e; rw [e] at hcq; simp at hcq)
                    stuckA (eta_none_ctor hcne)
                  rename_i hcq
                  have hceq : tbl.ctor = rl.ctor := by
                    first
                      | (rw [hctT]; exact zx_eq (ConLecheX86.F2.Prove.F7.M2c.RdA.fld_lt _ _ _) hc32 hcq)
                  refine wpS_rd (rd_fld (j := 1) (b := 4) (c := 12) (w := .W32) (kcells_env W (x := x1)
                    (S := s.regs.r14.toBitVec) (B := y.B) (by xent) (hEC _)) hRC rfl (by decide) (by omega))
                    (fun hr14 => ?_)
                  have ha14 : RdOK (s2.regs.rax.toBitVec + BitVec.ofNat 64 12) 4 :=
                    rdok_fld hwC hRC (by omega) (by omega)
                  bv_hiddenK (xstep 4)
                  all_goals bv_pruneK
                  refine wpS_rd (rd_fld (j := 1) (b := 4) (c := 12) (w := .W32) (kcells_env W (x := x1)
                    (S := s.regs.r14.toBitVec) (B := y.B) (by xent) (hET _)) hRT rfl (by decide) (by omega))
                    (fun hr15 => ?_)
                  have ha15 : RdOK (s3.regs.rax.toBitVec + BitVec.ofNat 64 12) 4 :=
                    rdok_fld hwT hRT (by omega) (by omega)
                  bv_hiddenK (xstep 3)
                  all_goals bv_pruneK
                  have hoj32 : Store.fld (wsC.getD (oC + 1) 0#64) 32 32 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.M2c.RdA.fld_lt _ _ _
                  have hoT32 : Store.fld (wsT.getD (oT + 1) 0#64) 32 32 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.M2c.RdA.fld_lt _ _ _
                  have hLwC : Store.fld (wsC.getD (oC + 1) 0#64) 32 32 + listWords cvj.lps.length ≤ limC :=
                    hcC.2.2.1.1
                  have hLwT : Store.fld (wsT.getD (oT + 1) 0#64) 32 32 + listWords cvT.lps.length ≤ limT :=
                    hcT.2.2.1.1
                  unfold listWords at hLwC hLwT
                  have hnC : Store.fld (wsC.getD (Store.fld (wsC.getD (oC + 1) 0#64) 32 32) 0#64) 0 32 =
                      cvj.lps.length := by
                    first
                      | exact hcC.2.2.1.2.1
                      | (have h := hcC.2.2.1.2.1; simp only [u32At] at h; simpa using h)
                  have hnT : Store.fld (wsT.getD (Store.fld (wsT.getD (oT + 1) 0#64) 32 32) 0#64) 0 32 =
                      cvT.lps.length := by
                    first
                      | exact hcT.2.2.1.2.1
                      | (have h := hcT.2.2.1.2.1; simp only [u32At] at h; simpa using h)
                  have hrsi := lea8 s2.regs.rdx.toBitVec hoj32
                  have hrdi := lea8 s3.regs.rdx.toBitVec hoT32
                  refine wpS_rd (rd_fld0 (w := .W32) (kcells_env W (x := x1) (S := s.regs.r14.toBitVec)
                    (B := y.B) (by xent) (hEC _)) hrsi (by omega) (by decide)) (fun hr16 => ?_)
                  refine wpS_rd (rd_fld0 (w := .W32) (kcells_env W (x := x1) (S := s.regs.r14.toBitVec)
                    (B := y.B) (by xent) (hET _)) hrdi (by omega) (by decide)) (fun hr17 => ?_)
                  have ha16 : RdOK (s2.regs.rdx.toBitVec + BitVec.setWidth 64
                      (BitVec.ofNat 32 (Store.fld (wsC.getD (oC + 1) 0#64) 32 32)) * 8#64) 4 := by
                    rw [hrsi]; exact rdok_fld0 hwC rfl (by omega) (by omega)
                  have ha17 : RdOK (s3.regs.rdx.toBitVec + BitVec.setWidth 64
                      (BitVec.ofNat 32 (Store.fld (wsT.getD (oT + 1) 0#64) 32 32)) * 8#64) 4 := by
                    rw [hrdi]; exact rdok_fld0 hwT rfl (by omega) (by omega)
                  have hl32 : cvj.lps.length < 2 ^ 32 := hnC ▸ ConLecheX86.F2.Prove.F7.M2c.RdA.fld_lt _ _ _
                  xrunH hk
                  case ht =>
                    rename_i hcn
                    have hlne : cvj.lps ≠ cvT.lps := by
                      first
                        | (intro e; rw [hnC, hnT, e] at hcn; simp at hcn)
                        | (intro e; rw [hnC, hnT, e] at hcn; simp [sw32_zx] at hcn)
                    stuckA (eta_none_lps hlne)
                  rename_i hcn _
                  have hlen : cvj.lps.length = cvT.lps.length := by
                    rw [← hnC, ← hnT]; exact ofNat_eq_lit hcn (ConLecheX86.F2.Prove.F7.M2c.RdA.fld_lt _ _ _) (ConLecheX86.F2.Prove.F7.M2c.RdA.fld_lt _ _ _)
                  xcut (.lps y.σ x1 φ3 ⟨rl, cvj, cnP, cnF, T, cvT, caps, s2.regs.rax.toBitVec,
                    s2.regs.rdx.toBitVec, s3.regs.rax.toBitVec, s3.regs.rdx.toBitVec, s4.regs.rax.toBitVec⟩ tbl
                    (Store.fld (wsC.getD (oC + 1) 0#64) 32 32)
                    (Store.fld (wsT.getD (oT + 1) 0#64) 32 32) 0)
                  case pre =>
                    refine ⟨com_mk W K hE hbp hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 rfl hkept ?_ hrep1 hgeo1 hext1
                      hφ3' hext1_pk, hG, hbp, hisK, hft4, ⟨_, _, by rw [← hgeo1.2.2.1]; exact hTA⟩, heta, hceq,
                      hlen, Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero i),
                      by rw [← hgeo1.2.2.1]; exact hLC, by rw [← hgeo1.2.2.1]; exact hLT, ?_, ?_, ?_, ?_⟩
                    · rw [hrl, hisK, hmod0, hft4]
                    · first | exact hrsi
                    · first | exact hrdi
                    · first
                        | (show (BitVec.setWidth 64 (BitVec.ofNat 32 (Store.fld (wsC.getD
                              (Store.fld (wsC.getD (oC + 1) 0#64) 32 32) 0#64) 0 32))).toNat = _
                           rw [zx_toNat (ConLecheX86.F2.Prove.F7.M2c.RdA.fld_lt _ _ _), hnC])
                    · first | rfl | simp
                  case mem =>
                    refine ⟨{ l0 with
                      w0 := s.regs.rdi.toBitVec, w8 := s.regs.rsi.toBitVec, w16 := s.regs.rdx.toBitVec,
                      w24 := s.regs.rcx.toBitVec, w32 := s2.regs.rax.toBitVec, w40 := s2.regs.rdx.toBitVec,
                      w48 := s3.regs.rax.toBitVec, w56 := s3.regs.rdx.toBitVec, w72 := s4.regs.rax.toBitVec,
                      w80 := BitVec.setWidth 64 (BitVec.ofNat 32 rl.ctor),
                      w88 := BitVec.setWidth 64 (BitVec.ofNat 32 T),
                      w96 := BitVec.setWidth 64 (BitVec.ofNat 32 cnP), w104 := 0#64 },
                      by simp only [LocArgs]; rw [← hst]; exact ⟨rfl, rfl, rfl, rfl⟩,
                      ⟨rfl, rfl, rfl, rfl, rfl, zx64 hc32, zx64 hT32, zx64 hp32⟩, rfl, ?_⟩
                    memA
                  case meas =>
                    first
                      | (simp only [rank]; omega)

end Regions

end ConLecheX86.F2.Prove.F7.M2c.RegionA
