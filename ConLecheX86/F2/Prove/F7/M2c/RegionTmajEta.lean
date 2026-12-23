import ConLecheX86.F2.Prove.F7.M2c.RegionB
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.M2c.RegionB
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.M2c

open_if_ns ConLecheX86.F2.Prove.F7

section Regions

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

local notation "VW" => ConLecheX86.F2.Prove.F7.KView.withEnv W

open_if_ns ConLecheX86.F2.Prove.F7.M2c

set_option maxHeartbeats 8000000 in
theorem r_tmaj_m1 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.M2c.Code.code_major_to_ctor k) (n : Nat)
    (hinf : (inferC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "infer"))
    (hwhnf : (whnfC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "whnf"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (y : KArgs VW MTA) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ : RState) (x : KImg VW) (φ : Nat) (g : G1) (mode : Nat) (tb? : Option ProjTableH)
    (hmode1 : mode = 1) :
    (cuts W K n y R ra t).Region ((majorToCtorC W K n).Outcome 0 y R ra t) (.tmaj σ x φ g mode tb?) := by
  intro s hpre m hmem
  simp only [cuts] at hpre hmem
  obtain ⟨l, hla, hlr, hl104, hm⟩ := hmem
  obtain ⟨hcom, hg1, hsp, hmode⟩ := hpre
  have htb : mode = 1 → ∃ tbl, tb? = some tbl := by
    rcases hmode with ⟨h0, -⟩ | ⟨-, -, tbl, h, -⟩
    · intro h; omega
    · intro _; exact ⟨tbl, h⟩
  obtain ⟨h14t, h15t, halt, hareat, hlolim, hlimt, hφn, hφt, hregs0, hxi0, hrep0, hacc0, hbp, h14, h15, hdf,
    hkept, hmod, hrep, hgeo, hext, hφ, hext_pk⟩ := id hcom
  have hacc : KAcc VW y.S y.B x := hacc0.of_geom hgeo
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, h14t]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, h15t]
  have hl176 : y.lo.toNat + 176 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlolim; omega
  have hfb : (fb t).toNat = t.regs.rsp.toBitVec.toNat - 168 := by
    simp only [fb, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  obtain ⟨hfr, hfw⟩ : StackAt 168 t.regs.rsp.toBitVec := hareat.guard (by omega)
  have e168 : t.regs.rsp.toBitVec - BitVec.ofNat 64 168 = s.regs.rbp.toBitVec := by rw [hbp]; rfl
  rw [e168] at hfr hfw
  have hspb : s.regs.rsp.toBitVec = s.regs.rbp.toBitVec := by rw [hsp, hbp]
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp, hfb]; omega
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hareat.below (n := 176) hl176
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 176 = s.regs.rsp.toBitVec - 8#64 by
      rw [hsp]; simp only [fb]; bv_omega] at this
  have hneed0 : y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by
    rw [hsp, hfb]; unfold cStackSlack at hlolim; omega
  have hmle : mode ≤ 1 := by rcases hmode with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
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
    have hi1 : (K y.fe n y.e).inferIO y.a.d y.a.m σ = .ok (v1, σ1) := hm1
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
      case hlo8 => omega
      case hal => exact hal0
      case hdf => rfl
      intro s3 ⟨k3, hd, hnum, hfn, hrax, hrdx, hhd⟩
      have hrax3 : s3.regs.rax.toBitVec.toNat = k3 := hrax
      have hrdx3 : s3.regs.rdx.toBitVec.toNat = hd := hrdx
      obtain ⟨vh, hvh⟩ := Option.isSome_iff_exists.mp hhd
      have hhd2 : (hd : Nat) + 3 ≤ x2.img.us.length := viewE_span hrep2.1 hvh
      have hdl : s3.regs.rdx.toBitVec.toNat < x2.img.us.length := by omega
      have hdl1 : s3.regs.rdx.toBitVec.toNat + 1 < x2.img.us.length := by omega
      simp only [KAt, KCells, StoreCells2, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
      have hB2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := by rw [← hB]; exact RdOK.of_wr hacc2.1.2.1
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
        have hdl2 : s3.regs.rdx.toBitVec.toNat + 2 < x2.img.us.length := by omega
        have hdl3 : s3.regs.rdx.toBitVec.toNat + 3 < x2.img.us.length := by omega
        have hcx : (BitVec.setWidth 64 (x2.img.us.getD (s3.regs.rdx.toBitVec.toNat + 3) 0#32)).toNat + 2 <
            x2.img.us.length := by
          rw [const_lpsU_toNat hrdx3 hw1 hT'32 hust32]
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hus2
        xrunH hk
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
          rename_i htag hTe hn1
          exact absurd hmode1 (fun e => ne_of_beqB hn1 (by rw [hl104, e]))
        ·
          rename_i htag hTe h1
          have hm1 : mode = 1 := mode_of hmle (by decide) (hl104.symm.trans h1)
          subst hm1
          obtain ⟨-, hK, tbl, htbl, hTA, htbc⟩ : (1 : Nat) = 1 ∧ y.a.isK = false ∧
              ∃ tbl, tb? = some tbl ∧ (∃ rdx rcx, TableAt y.x.env tbl g.tw rdx rcx) ∧
                tbl.ctor = g.rl.ctor := by
            rcases hmode with ⟨h, -⟩ | h
            · omega
            · exact h
          subst htbl
          have hT32 : g.T < 2 ^ 32 := hg1.2.2.2.2.2.2.1
          rw [const_nameU hrdx3 hw1 hT'32 hust32, hlr.2.2.2.2.2.2.1] at hTe
          have hTe' : T' = g.T := by
            have := congrArg BitVec.toNat hTe
            simp only [BitVec.toNat_ofNat] at this
            rwa [Nat.mod_eq_of_lt (Nat.lt_trans hT'32 (by decide)),
              Nat.mod_eq_of_lt (Nat.lt_trans hT32 (by decide))] at this
          subst hTe'
          have hG2env : x2.env = y.x.env := hG2.2.2.1
          obtain ⟨rdxT, rcxT, oT, p, cT, -, -, htw, -, -, -, -, hp0, hple, htbT⟩ := hG2env.symm ▸ hTA
          obtain ⟨ws, lim, o, hcase, hC, hcr, hlim, hrd, hbpos, hbw⟩ :=
            crec_caseB hrep2.2.2.1.1 hacc2.2.2.1 (hG2env.symm ▸ hg1.2.2.1)
          have ho6 := hcr.1
          have hetle : x2.env.et ≤ x2.env.ews.length := hrep2.2.2.1.1.et_le
          have hrtle : x2.env.rt ≤ x2.env.rws.length := hrep2.2.2.1.1.rt_le
          have hebw : x2.env.eb.toNat + 8 * x2.env.ews.length ≤ 2 ^ 64 := hrep2.2.2.1.1.eb_geom.2
          have hebp : 0 < x2.env.eb.toNat := hrep2.2.2.1.1.eb_geom.1
          have hrdE : RdOK x2.env.eb (8 * x2.env.ews.length) := RdOK.of_wr hacc2.2.2.1.1
          have hrdR : RdOK x2.env.rb (8 * x2.env.rws.length) := RdOK.of_wr hacc2.2.2.1.2.2.2
          have hp2 : p + 2 ≤ x2.env.et := by unfold tableWords at hple; omega
          have h8p8 : 8 * p + 8 < 2 ^ 64 := by omega
          have h8p : 8 * p < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ 8) h8p8
          have hpw : p + 1 < x2.env.ews.length := by omega
          have hnP : fld (x2.env.ews.getD (p + 1) 0) 0 32 = tbl.numParams := (table_fields htbT).2.2
          have hnF : fld (x2.env.ews.getD p 0) 32 32 = tbl.numFields := (table_fields htbT).2.1
          have hnF32 : tbl.numFields < 2 ^ 32 := by
            rw [← hnF]; unfold ConLecheX86.Prove.Store.fld; exact Nat.mod_lt _ (by decide)
          have hrax3' : s3.regs.rax.toBitVec.toNat = margs.length := by rw [hrax3, hmlen]
          have hX12 : σ.store.Ext σ2.store := hext1.trans hext2
          have hX12_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)
          have hG12 : KGeom VW x x2 := hgeo1.trans hgeo2
          have hΦ12 : φ2 ≤ φ := Nat.le_trans hφ2 hφ1
          have hcnt := viewLs_count hrep2.1 husL
          have hm32 : margs.length < 2 ^ 32 := by
            rw [hmlen]; exact Nat.lt_of_le_of_lt (by simpa using numArgs_le _ _ _ _ hnum) hv2
          have hr8t : (BitVec.setWidth 64 (x2.img.us.getD
              ((BitVec.setWidth 64 (x2.img.us.getD (s3.regs.rdx.toBitVec.toNat + 3) 0#32)).toNat + 2)
              0#32)).toNat = usL.length := by
            rw [const_lpsU_toNat hrdx3 hw1 hT32 hust32]
            exact count_U hcnt.1 hcnt.2
          dsimp only [ConLecheX86.F2.Prove.F7.KView.withEnv]
          simp only [EnvCells]
          generalize hr8g : (BitVec.setWidth 64 (x2.img.us.getD
              ((BitVec.setWidth 64 (x2.img.us.getD (s3.regs.rdx.toBitVec.toNat + 3) 0#32)).toNat + 2)
              0#32)) = r8v
          rw [hr8g] at hr8t
          generalize hug : (BitVec.setWidth 64 (x2.img.us.getD (s3.regs.rdx.toBitVec.toNat + 3) 0#32)) = ustv
          have hustv : ustv.toNat = ust := by
            rw [← hug]; exact const_lpsU_toNat hrdx3 hw1 hT32 hust32
          rw [hlr.2.2.2.2.1, htw]
          xrunH hk
          ·
            rename_i hne
            have hvP : v.toNat = tbl.numParams := by
              rw [← hv]
              first
                | (rw [ixT1 h8p8]; exact (ConLecheX86.Prove.Env.TblWord.sw_low _).trans hnP)
                | (rw [tbl_w1lo h8p]; exact hnP)
            have hno : ¬ (g.T = g.T ∧ margs.length = tbl.numParams ∧ usL.length = g.cvT.lps.length) := by
              rintro ⟨-, hq, -⟩
              refine ne_of_beqB hne (BitVec.eq_of_toNat_eq ?_)
              rw [hrax3', hvP]
              exact hq
            xcut (.stuck σ2 x2 φ2)
            case pre =>
              exact ⟨Com.step W K hcom (tailAt_eta_stuck hi1 hw2 (hsp2 _ hvh) husL hno) hrep2
                hG12 hX12 hΦ12 hX12_pk rfl rfl rfl rfl hkept, hl2m⟩
            case mem =>
              refine ⟨{ l with
                w64 := BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)
                w112 := ustv
                w120 := s3.regs.rax.toBitVec }, hla.2.2.1, ?_⟩
              simp only [MemF, Fr, Saved, LocCells, KCells, StoreCells2, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
                ConLecheX86.Prove.F7.TowerCell]
              dsimp only [ConLecheX86.F2.Prove.F7.KView.withEnv]
              simp only [EnvCells]
              rw [← hbp, hB, hlr.2.2.2.2.1, htw]
              rw [hspb] at hm
              xsep hm
            case meas => simp [rank]
          rename_i hqP
          have hvP : v.toNat = tbl.numParams := by
            rw [← hv]
            first
              | (rw [ixT1 h8p8]; exact (ConLecheX86.Prove.Env.TblWord.sw_low _).trans hnP)
              | (rw [tbl_w1lo h8p]; exact hnP)
          have hpEq : margs.length = tbl.numParams := by
            have h := congrArg BitVec.toNat hqP
            rw [hrax3', hvP] at h
            exact h
          have h8o : 8 * o < 2 ^ 64 := by omega
          rw [← htw, hlr.2.2.1, hC, hlr.2.2.2.1]
          obtain ⟨rdxQ, rcxQ, htabQ⟩ := hTA
          have hTA : ∃ rdx rcx, TableAt y.x.env tbl g.tw rdx rcx := ⟨rdxQ, rcxQ, htabQ⟩
          rcases hcase with ⟨hb, hws, hlm⟩ | ⟨hb, hws, hlm⟩ <;> rw [← hb, ← hws]
          rotate_left
          all_goals
            as_aux_lemma =>
              obtain ⟨q, H⟩ := tab_readB hrep2.2.2.1.1 hacc2.2.2.1 (by rw [hG2env]; exact htabQ)
              try rw [← hb, ← hws] at H
              obtain ⟨htwq, hq0, hq2, hrdQ, hbpQ, hbwQ, -, hqF, -⟩ := H
              have h8q : 8 * q < 2 ^ 64 := by omega
              rw [htwq]
              xstep 2
              generalize hol : (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD
                (((BitVec.ofNat 64 (8 * o)).toNat + 12) / 8) 0#64 >>>
                  (8 * (((BitVec.ofNat 64 (8 * o)).toNat + 12) % 8))))) = ol
              have hp : ol.toNat = fld (ws.getD (o + 1) 0) 32 32 := by rw [← hol, crec_w1hi h8o]
              have hpl : ol.toNat < ws.length := by
                have h1 := hcr.2.2.1.1
                unfold listWords at h1
                rw [hp]; omega
              have hol32 : ol.toNat < 2 ^ 32 := by rw [hp]; unfold ConLecheX86.Prove.Store.fld; exact Nat.mod_lt _ (by decide)
              have hc8E : (BitVec.setWidth 64 (BitVec.setWidth 32
                  (ws.getD (BitVec.toNat (ol * 8#64) / 8) 0#64))).toNat = g.cvT.lps.length := by
                rw [ix0B rfl hol32, ConLecheX86.Prove.Env.TblWord.sw_low, hp]
                exact crec_lps_count hcr
              have hc8V : ∀ {X : BitVec 64}, BitVec.setWidth 64 (BitVec.setWidth 32
                  (ws.getD (BitVec.toNat (ol * 8#64) / 8) 0#64)) = X → X.toNat = g.cvT.lps.length :=
                fun h => h ▸ hc8E
              xrunH hk
              ·
                rename_i hne
                have hno : ¬ (g.T = g.T ∧ margs.length = tbl.numParams ∧ usL.length = g.cvT.lps.length) := by
                  rintro ⟨-, -, hq⟩
                  refine ne_of_beqB hne (BitVec.eq_of_toNat_eq ?_)
                  rw [hr8t]
                  first
                    | rw [hc8E]
                    | rw [hc8V (by assumption)]
                  first | exact hq | omega
                xcut (.stuck σ2 x2 φ2)
                case pre =>
                  exact ⟨Com.step W K hcom (tailAt_eta_stuck hi1 hw2 (hsp2 _ hvh) husL hno) hrep2
                    hG12 hX12 hΦ12 hX12_pk rfl rfl rfl rfl hkept, hl2m⟩
                case mem =>
                  refine ⟨{ l with
                    w64 := BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)
                    w112 := ustv
                    w120 := s3.regs.rax.toBitVec }, hla.2.2.1, ?_⟩
                  simp only [MemF, Fr, Saved, LocCells, KCells, StoreCells2, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
                    ConLecheX86.Prove.F7.TowerCell]
                  dsimp only [ConLecheX86.F2.Prove.F7.KView.withEnv]
                  simp only [EnvCells]
                  rw [← hbp, hB, hlr.2.2.1, hC, hlr.2.2.2.1, hlr.2.2.2.2.1, htwq, ← hb, ← hws]
                  rw [hspb] at hm
                  xsep hm
                case meas => simp [rank]
              rename_i hqL
              have hlEq : usL.length = g.cvT.lps.length := by
                have h := congrArg BitVec.toNat hqL
                rw [hr8t] at h
                first
                  | rw [hc8E] at h
                  | rw [hc8V (by assumption)] at h
                first | exact h | omega
              xcut (.buf σ2 x2 φ2 g 1 (some tbl) ⟨v2, ust, margs, tbl.numFields⟩)
              case pre =>
                refine ⟨Com.step W K hcom (tailAt_eta_buf hi1 hw2 (hsp2 _ hvh) husL hpEq hlEq htbc) hrep2
                    hG12 hX12 hΦ12 hX12_pk rfl rfl rfl rfl hkept,
                  hg1, hsp, Or.inr ⟨rfl, hK, tbl, rfl, hTA, htbc⟩,
                  ⟨hl2, by rw [hnum, hmlen], hmargs, ⟨hd, hfn, hvh⟩, hm32, hnF32, by decide,
                    fun h => absurd h (by decide), fun _ => ⟨tbl, rfl, rfl⟩⟩, ?_⟩
                first
                  | (rw [tbl_w0hi h8q]; exact hqF)
                  | (rw [← hv, tbl_w0hi h8q]; exact hqF)
              case mem =>
                refine ⟨{ l with
                  w64 := BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)
                  w112 := ustv
                  w120 := s3.regs.rax.toBitVec }, hla, hlr, hl104, ⟨?_, ?_, ?_⟩, ?_⟩
                · exact BitVec.eq_of_toNat_eq (by
                    rw [zx32 hax2 hv2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hv2 (by decide))])
                · exact BitVec.eq_of_toNat_eq (by
                    rw [hustv, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (Nat.lt_trans hust32 (by decide))])
                · exact BitVec.eq_of_toNat_eq (by
                    rw [hrax3', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hm32 (by decide))])
                simp only [MemF, Fr, Saved, LocCells, KCells, StoreCells2, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
                  ConLecheX86.Prove.F7.TowerCell]
                dsimp only [ConLecheX86.F2.Prove.F7.KView.withEnv]
                simp only [EnvCells]
                rw [← hbp, hB, hlr.2.2.1, hC, hlr.2.2.2.1, hlr.2.2.2.2.1, htwq, ← hb, ← hws]
                rw [hspb] at hm
                xsep hm
              case meas => simp [rank]
      ·
        have hnc : ∀ nn uu, vh ≠ .const nn uu := fun nn uu he => hvc ⟨nn, uu, he⟩
        xrunH hk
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
