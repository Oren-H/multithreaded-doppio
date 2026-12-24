import ConLecheX86.F2.Prove.F7.M2c.RegionB
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Store.GivenWords

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

open ConLecheX86.F2.Store.Given (wpS_rd rd_tag rd_unit acc_unit acc_unit0 wd_hi wd_acc)
namespace ConLecheX86.F2.Prove.F7.M2c.RegionB
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.M2c

open_if_ns ConLecheX86.F2.Prove.F7

section Regions

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

local notation "VW" => ConLecheX86.F2.Prove.F7.KView.withEnv W

open_if_ns ConLecheX86.F2.Prove.F7.M2c

set_option maxHeartbeats 16000000 in
theorem r_tmaj_m0 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.M2c.Code.code_major_to_ctor k) (n : Nat)
    (hinf : (asksInferC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "asks_infer"))
    (hwhnf : (whnfC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "whnf"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (y : KArgs VW MTA) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ : RState) (x : KImg VW) (φ : Nat) (g : G1) (mode : Nat) (tb? : Option ProjTableH)
    (hmode1 : mode ≠ 1) :
    (cuts W K n y R ra t).Region ((majorToCtorC W K n).Outcome 0 y R ra t) (.tmaj σ x φ g mode tb?) := by
  intro s hpre m hmem
  simp only [cuts] at hpre hmem
  obtain ⟨l, hla, hlr, hl104, hm⟩ := hmem
  obtain ⟨hcom, hg1, hsp, hmode⟩ := hpre
  have htb : mode = 1 → ∃ tbl, tb? = some tbl := by
    rcases hmode with ⟨h0, -⟩ | ⟨-, -, tbl, h, -⟩
    · intro h; lia
    · intro _; exact ⟨tbl, h⟩
  obtain ⟨h14t, h15t, halt, hareat, hlolim, hlimt, hφn, hφt, hregs0, hxi0, hrep0, hacc0, hbp, h14, h15, hdf,
    hkept, hmod, hrep, hgeo, hext, hφ, hext_pk⟩ := id hcom
  have hacc : KAcc VW y.S y.B x := hacc0.of_geom hgeo
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, h14t]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, h15t]
  have hl176 : y.lo.toNat + 176 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlolim; lia
  have hfb : (fb t).toNat = t.regs.rsp.toBitVec.toNat - 168 := by
    simp only [fb, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  obtain ⟨hfr, hfw⟩ : StackAt 168 t.regs.rsp.toBitVec := hareat.guard (by lia)
  have e168 : t.regs.rsp.toBitVec - BitVec.ofNat 64 168 = s.regs.rbp.toBitVec := by rw [hbp]; rfl
  rw [e168] at hfr hfw
  have hspb : s.regs.rsp.toBitVec = s.regs.rbp.toBitVec := by rw [hsp, hbp]
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp, hfb]; lia
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hareat.below (n := 176) hl176
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 176 = s.regs.rsp.toBitVec - 8#64 by
      rw [hsp]; simp only [fb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hneed0 : y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by
    rw [hsp, hfb]; unfold cStackSlack at hlolim; lia
  have hmle : mode ≤ 1 := by rcases hmode with ⟨h, -⟩ | ⟨h, -⟩ <;> lia
  have hmaj32 : y.a.m < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep0.1.wf2 hregs0.2.2.2.2.1
  have hlive : LiveE σ.store y.a.m := hregs0.2.2.2.2.1.ext hext
  simp only [MemF, Fr, Saved, LocCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell] at hm
  rw [← hbp, hS, hB] at hm
  xenterB_at hk "major_to_ctor__tmaj" hm
  xrunH hk
  xcallK2 hinf with (ConLecheX86.F2.Prove.F7.KArgs.next VW y x σ φ (⟨y.a.m, true, y.a.d⟩ : HFD)) (frame := F1)
  case hmem =>
    simp only [KAt, ConLecheX86.F2.Prove.F7.KArgs.next, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
    rw [hspb, ← hS, ← hB]
    xent
  case h14 => exact hS.symm
  case h15 => exact hB.symm
  case hregs =>
    refine ⟨zx32 (by rw [hla.2.2.1]; exact hregs0.2.2.1) hmaj32, rfl, ?_, hlive⟩
    show l.w24.toNat = y.a.d
    rw [hla.2.2.2]; exact hregs0.2.2.2.1
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφn
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlolim
  case hneed => exact hneed0
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (mtc_end_of W K hg' h14 h15 hkept (endB_any hm' (by xent))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    have hi1 : asks ((K y.fe n y.e).inferIO y.a.d y.a.m) σ = .ok (v1, σ1) := hm1
    have hax1 : s1.regs.rax.toBitVec.toNat = v1 := hres1.1
    have hl1 : LiveE σ1.store v1 := hres1.2
    have hG1 : KGeom VW y.x x1 := hgeo.trans hgeo1
    have hX1 : y.σ.store.Ext σ1.store := hext.trans hext1
    have hX1_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)
    have hΦ1 : φ1 ≤ y.φ := Nat.le_trans hφ1 hφ
    have hv1 : v1 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hl1
    simp only [KAt, ConLecheX86.F2.Prove.F7.KArgs.next, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
    xrunH hk
    xcallK2 hwhnf with (ConLecheX86.F2.Prove.F7.KArgs.next VW y x1 σ1 φ1 (⟨v1, y.a.d⟩ : HD)) (frame := F2)
    case hmem =>
      simp only [KAt, ConLecheX86.F2.Prove.F7.KArgs.next, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
      xent
    case h14 => exact hS.symm
    case h15 => exact hB.symm
    case hregs =>
      refine ⟨zx32 hax1 hv1, ?_, hl1⟩
      show l.w24.toNat = y.a.d
      rw [hla.2.2.2]; exact hregs0.2.2.2.1
    case hrep => exact hrep1
    case hn => exact Nat.le_trans hΦ1 hφn
    case htop => exact Nat.le_trans hΦ1 hφt
    case hlo => exact hlolim
    case hneed => exact hneed0
    case hacc => exact hacc0.of_geom hG1
    case hxacc => trivial
    case harea => exact harea8
    case hal => exact hal0
    case hdf => rfl
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (mtc_end_of W K hg' h14 h15 hkept (endB_any hm' (by xent))))
    case hret =>
      intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
      have hw2 : (K y.fe n y.e).whnf y.a.d v1 σ1 = .ok (v2, σ2) := hm2
      have hax2 : s2.regs.rax.toBitVec.toNat = v2 := hres2.1
      have hl2 : LiveE σ2.store v2 := hres2.2
      have hG2 : KGeom VW y.x x2 := hG1.trans hgeo2
      have hX2 : y.σ.store.Ext σ2.store := hX1.trans hext2
      have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hext2 hX1_pk hext2_pk)
      have hΦ2 : φ2 ≤ y.φ := Nat.le_trans hφ2 hΦ1
      have hv2 : v2 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep2.1.wf2 hl2
      have hacc2 : KAcc VW y.S y.B x2 := hacc0.of_geom hG2
      simp only [KAt, ConLecheX86.F2.Prove.F7.KArgs.next, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
      xrunH hk
      refine F2.Prove.F7.wpS_callSpineLen _ (F := ?F3) (by xtgt) hsl y x2 σ2 φ2 emp v2 ?hmem ?h14 ?h15
        ?hrdi ?he ?hrep ?hacc ?harea ?hlo8 ?hal ?hdf ?hret
      case hmem =>
        simp only [KAt, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
        xent
      case h14 => exact hS.symm
      case h15 => exact hB.symm
      case hrdi => exact zx32 hax2 hv2
      case he => exact hl2
      case hrep => exact hrep2
      case hacc => exact hacc2
      case harea => exact harea8
      case hlo8 => lia
      case hal => exact hal0
      case hdf => rfl
      intro s3 ⟨k3, hd, hnum, hfn, hrax, hrdx, hhd⟩
      have hrax3 : s3.regs.rax.toBitVec.toNat = k3 := hrax
      have hrdx3 : s3.regs.rdx.toBitVec.toNat = hd := hrdx
      obtain ⟨vh, hvh⟩ := Option.isSome_iff_exists.mp hhd
      have hhd2 : (hd : Nat) + 3 ≤ x2.img.us.length := viewE_span hrep2.1 hvh
      have hdl : s3.regs.rdx.toBitVec.toNat < x2.img.us.length := by lia
      have hdl1 : s3.regs.rdx.toBitVec.toNat + 1 < x2.img.us.length := by lia
      simp only [KAt, KCells, StoreCells2, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
      have hB2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := by rw [← hB]; exact hacc2.1.2.1
      simp only [hB]
      have hhd32 : hd < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep2.1.wf2 hhd
      obtain ⟨margs, hmargs, hmlen⟩ := appArgs_of_numArgs hnum
      have hsp2 : ∀ v, σ2.store.viewE? hd = some v → Spine σ2.store v2 hd v margs := fun v hv => ⟨hfn, hv, hmargs⟩
      have hl2m : LiveE σ2.store y.a.m := hlive.ext (hext1.trans hext2)
      by_cases hvc : ∃ T' ust, vh = .const T' ust
      · obtain ⟨T', ust, rfl⟩ := hvc
        obtain ⟨hw1, hT'32, hust32, usL, husL⟩ := viewE_const hrep2.1 hvh
        have hus2 := viewLs_span hrep2.1 husL
        obtain ⟨-, -, -, hend2, -⟩ := live_facts2 hrep2.1 hvh
        have hu8 : (Node.e (NodeE.const T' ust)).units = 8 := by simp [Node.units, Node.small, Node.words]
        rw [hu8] at hend2
        have hdl2 : s3.regs.rdx.toBitVec.toNat + 2 < x2.img.us.length := by lia
        have hdl3 : s3.regs.rdx.toBitVec.toNat + 3 < x2.img.us.length := by lia
        have hcx : (BitVec.setWidth 64 (x2.img.us.getD (s3.regs.rdx.toBitVec.toNat + 3) 0#32)).toNat + 2 <
            x2.img.us.length := by
          rw [const_lpsU_toNat hrdx3 hw1 hT'32 hust32]
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hus2
        xnorm
        have hul : x2.img.us.length ≤ 2 ^ 32 := hrep2.1.arena.len ▸ hrep2.1.wf2.cap_le
        have a1 := acc_unit0 (i := s3.regs.rdx.toBitVec) 1 hB2 (by lia) (by lia)
        have a2 := acc_unit (i := s3.regs.rdx.toBitVec) 8 4 hB2 (by lia) (by lia)
        have a3 := acc_unit (i := s3.regs.rdx.toBitVec) 12 4 hB2 (by lia) (by lia)
        refine wpS_rd (rd_unit (B := s.regs.r15.toBitVec) (i := s3.regs.rdx.toBitVec) (us := x2.img.us) 12 3 (by xent) rfl hdl3) (fun g3 => ?_)
        refine wpS_rd (rd_unit (B := s.regs.r15.toBitVec) (i := s3.regs.rdx.toBitVec) (us := x2.img.us) 8 2 (by xent) rfl hdl2) (fun g2 => ?_)
        refine wpS_rd (rd_tag (B := s.regs.r15.toBitVec) (i := s3.regs.rdx.toBitVec) (us := x2.img.us) (by xent) hdl) (fun g1 => ?_)
        bv_hiddenK (xstep 8)
        rotate_left 2
        have a4 := acc_unit (i := BitVec.setWidth 64 (x2.img.us.getD (s3.regs.rdx.toBitVec.toNat + 3) 0#32)) 8 4 hB2 (by lia) (by lia)
        refine wpS_rd (rd_unit (B := s.regs.r15.toBitVec) (i := BitVec.setWidth 64 (x2.img.us.getD (s3.regs.rdx.toBitVec.toNat + 3) 0#32)) (us := x2.img.us) 8 2 (by xent) rfl hcx) (fun g4 => ?_)
        bv_hiddenK (xstep 5)
        rotate_right 2
        ·
          rename_i htag
          rw [hrdx3] at htag
          exact absurd rfl (not_const_of_tag hrep2.1 hvh htag T' ust)
        ·
          rename_i _ hne
          rw [const_nameU hrdx3 hw1 hT'32 hust32, hlr.2.2.2.2.2.2.1] at hne
          have hne' : T' ≠ g.T := by
            intro he; subst he; simp at hne
          xcut (.stuck σ2 x2 φ2)
          case pre =>
            refine ⟨Com.step W K hcom (tailAt_neT hmle htb hi1 hw2 (hsp2 _ hvh) husL hne') hrep2
              (hgeo1.trans hgeo2) (hext1.trans hext2) (Nat.le_trans hφ2 hφ1) (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk) rfl rfl rfl rfl hkept, hl2m⟩
          case mem =>
            refine ⟨{ l with w64 := BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec) }, hla.2.2.1, ?_⟩
            simp only [MemF, Fr, Saved, LocCells, KCells, StoreCells2, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
            rw [← hbp, hB]
            rw [hspb] at hm
            xsep hm
          case meas => simp [rank]
        ·
          rename_i htag hTe h1
          exact absurd (mode_of hmle (by decide) (hl104.symm.trans h1)) hmode1
        ·
          rename_i htag hTe hn1
          obtain rfl : mode = 0 := by lia
          rw [const_nameU hrdx3 hw1 hT'32 hust32, hlr.2.2.2.2.2.2.1] at hTe
          have hT32 : g.T < 2 ^ 32 := hg1.2.2.2.2.2.2.1
          have hcnP32 : g.cnP < 2 ^ 32 := hg1.2.2.2.2.2.2.2.1
          have hTe' : T' = g.T := by
            have := congrArg BitVec.toNat hTe
            simp only [BitVec.toNat_ofNat] at this
            rwa [Nat.mod_eq_of_lt (Nat.lt_trans hT'32 (by decide)),
              Nat.mod_eq_of_lt (Nat.lt_trans hT32 (by decide))] at this
          subst hTe'
          have hG2env : x2.env = y.x.env := hG2.2.2.1
          obtain ⟨ws, lim, o, hcase, hC, hcr, hlim, hrd, hbpos, hbw⟩ :=
            crec_caseB hrep2.2.2.1.1 hacc2.2.2.1 (hG2env.symm ▸ hg1.2.1)
          dsimp only [ConLecheX86.F2.Prove.F7.KView.withEnv]
          simp only [EnvCells]
          rw [hlr.1, hC, hlr.2.1]
          have ho6 := hcr.1
          have hcase' := hcase
          rcases hcase' with ⟨hb, hws, -⟩ | ⟨hb, hws, -⟩ <;> rw [← hb, ← hws]
          all_goals
            xnorm
            have h8o : 8 * o < 2 ^ 64 := by lia
            have o12 : (g.bj + BitVec.ofNat 64 (8 * o) + 12#64 - g.bj).toNat = 8 * (o + 1) + 4 := by
              rw [BitVec.add_assoc, X86WP.bv_add_sub_cancel_left]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
            have a5 : RdOK (g.bj + BitVec.ofNat 64 (8 * o) + 12#64) 4 := wd_acc hrd o12 (by lia)
            refine wpS_rd (wd_hi (a := g.bj) (ws := ws) (ea := g.bj + BitVec.ofNat 64 (8 * o) + 12#64) (by xent) o12 (by lia)) (fun g5 => ?_)
            xstep 2
            generalize hol : BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 1) 0#64 >>> 32)) = ol
            have hp : ol.toNat = fld (ws.getD (o + 1) 0) 32 32 := by rw [← hol]; exact ConLecheX86.Prove.Env.TblWord.sw_hi _
            have hpl : ol.toNat < ws.length := by
              have h1 := hcr.2.2.1.1
              unfold listWords at h1
              rw [hp]; lia
            have hcnt := viewLs_count hrep2.1 husL
            have hr8 : v.toNat = usL.length := by
              rw [← hv, const_lpsU_toNat hrdx3 hw1 hT'32 hust32]
              exact count_U hcnt.1 hcnt.2
            have hol32 : ol.toNat < 2 ^ 32 := by rw [hp]; unfold ConLecheX86.Prove.Store.fld; exact Nat.mod_lt _ (by decide)
            have hm32 : margs.length < 2 ^ 32 := by
              rw [hmlen]; exact Nat.lt_of_le_of_lt (by simpa using numArgs_le _ _ _ _ hnum) hv2
            have hrax3' : s3.regs.rax.toBitVec.toNat = margs.length := by rw [hrax3, hmlen]
            have hX12 : σ.store.Ext σ2.store := hext1.trans hext2
            have hX12_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)
            have hG12 : KGeom VW x x2 := hgeo1.trans hgeo2
            have hΦ12 : φ2 ≤ φ := Nat.le_trans hφ2 hφ1
            have hw96 : l.w96 = BitVec.ofNat 64 g.cnP := hlr.2.2.2.2.2.2.2
            have hc8E : (BitVec.setWidth 64 (BitVec.setWidth 32
                (ws.getD (BitVec.toNat (ol * 8#64) / 8) 0#64))).toNat = g.cvj.lps.length := by
              rw [ix0B rfl hol32, ConLecheX86.Prove.Env.TblWord.sw_low, hp]
              exact crec_lps_count hcr
            xrunH hk
            ·
              rename_i hne
              have hne' : g.cvj.lps.length ≠ usL.length := fun h => by
                exact ne_of_beqB hne (BitVec.eq_of_toNat_eq (by rw [hr8, hc8E, h]))
              xcut (.stuck σ2 x2 φ2)
              case pre =>
                exact ⟨Com.step W K hcom (kTail_stuck hi1 hw2 (hsp2 _ hvh) husL
                  (fun h => hne' h.2.1)) hrep2 hG12 hX12 hΦ12 hX12_pk rfl rfl rfl rfl hkept, hl2m⟩
              case mem => mem_stuck_j
              case meas => simp [rank]
            ·
              rename_i hce hlt
              have hlt' : margs.length < g.cnP := by
                have := ult_trueB hlt
                rwa [hrax3', hw96, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hcnP32 (by decide))] at this
              xcut (.stuck σ2 x2 φ2)
              case pre =>
                exact ⟨Com.step W K hcom (kTail_stuck hi1 hw2 (hsp2 _ hvh) husL
                  (fun h => absurd h.2.2 (Nat.not_le.mpr hlt'))) hrep2 hG12 hX12 hΦ12 hX12_pk rfl rfl rfl rfl hkept, hl2m⟩
              case mem => mem_stuck_j
              case meas => simp [rank]
            ·
              rename_i hce hge _
              have hce' : g.cvj.lps.length = usL.length := by rw [← hc8E, ← hce, hr8]
              have hge' : g.cnP ≤ margs.length := by
                have := ult_falseB hge
                rwa [hrax3', hw96, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hcnP32 (by decide))] at this
              obtain ⟨-, hK, htbn⟩ : 0 = 0 ∧ y.a.isK = true ∧ tb? = none := by
                rcases hmode with h | ⟨h, -⟩
                · exact h
                · lia
              xcut (.buf σ2 x2 φ2 g 0 tb? ⟨v2, ust, margs, 0⟩)
              case pre =>
                refine ⟨Com.step W K hcom (kTail_buf hi1 hw2 (hsp2 _ hvh) husL hce' hge') hrep2 hG12 hX12 hΦ12 hX12_pk
                  rfl rfl rfl rfl hkept, hg1, hsp, Or.inl ⟨rfl, hK, htbn⟩,
                  ⟨hl2, by rw [hnum, hmlen], hmargs, ⟨hd, hfn, hvh⟩, hm32, Nat.two_pow_pos 32, by decide,
                    fun _ => ⟨rfl, hge'⟩, fun h => absurd h (by decide)⟩, ?_⟩
                first | rfl | simp
              case mem =>
                refine ⟨{ l with
                  w64 := BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)
                  w112 := BitVec.setWidth 64 (x2.img.us.getD (s3.regs.rdx.toBitVec.toNat + 3) 0#32)
                  w120 := s3.regs.rax.toBitVec }, hla, hlr, hl104, ⟨?_, ?_, ?_⟩, ?_⟩
                · exact BitVec.eq_of_toNat_eq (by
                    rw [zx32 hax2 hv2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hv2 (by decide))])
                · exact BitVec.eq_of_toNat_eq (by
                    rw [const_lpsU_toNat hrdx3 hw1 hT'32 hust32, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (Nat.lt_trans hust32 (by decide))])
                · exact BitVec.eq_of_toNat_eq (by
                    rw [hrax3', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hm32 (by decide))])
                simp only [MemF, Fr, Saved, LocCells, KCells, StoreCells2, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
                dsimp only [ConLecheX86.F2.Prove.F7.KView.withEnv]
                simp only [EnvCells]
                rw [← hbp, hB, hlr.1, hC, hlr.2.1, ← hb, ← hws]
                rw [hspb] at hm
                xsep hm
              case meas => simp [rank]
      ·
        have hnc : ∀ nn uu, vh ≠ .const nn uu := fun nn uu he => hvc ⟨nn, uu, he⟩
        xnorm
        have hul : x2.img.us.length ≤ 2 ^ 32 := hrep2.1.arena.len ▸ hrep2.1.wf2.cap_le
        have a1 := acc_unit0 (i := s3.regs.rdx.toBitVec) 1 hB2 (by lia) (by lia)
        refine wpS_rd (rd_tag (B := s.regs.r15.toBitVec) (i := s3.regs.rdx.toBitVec) (us := x2.img.us) (by xent) hdl) (fun g1 => ?_)
        bv_hiddenK (xstep 2)
        ·
          rename_i htag
          rw [hrdx3] at htag
          xcut (.stuck σ2 x2 φ2)
          case pre =>
            refine ⟨Com.step W K hcom (tailAt_notConst hmle htb hi1 hw2 (hsp2 _ hvh) hnc) hrep2
              (hgeo1.trans hgeo2) (hext1.trans hext2) (Nat.le_trans hφ2 hφ1) (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk) rfl rfl rfl rfl hkept, hl2m⟩
          case mem =>
            refine ⟨{ l with w64 := BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec) }, hla.2.2.1, ?_⟩
            simp only [MemF, Fr, Saved, LocCells, KCells, StoreCells2, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
            rw [← hbp, hB]
            rw [hspb] at hm
            xsep hm
          case meas => simp [rank]
        all_goals
          exfalso
          have htag : BitVec.setWidth 8 (x2.img.us.getD s3.regs.rdx.toBitVec.toNat 0#32) = 4#8 := by
            assumption
          rw [hrdx3] at htag
          obtain ⟨T', ust, he⟩ := const_of_tag hrep2.1 hvh htag
          exact hvc ⟨T', ust, he⟩

end Regions

end ConLecheX86.F2.Prove.F7.M2c.RegionB
