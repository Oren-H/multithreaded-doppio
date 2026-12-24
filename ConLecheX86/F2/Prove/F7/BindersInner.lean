import ConLecheX86.F2.Prove.F7.BindersMeets2
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Binders
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.Binders

open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

omit [XHost] in
/-- The frame's 88 bytes: the locals, then the four saved words. -/
theorem region88 (r : BitVec 64) :
    memRegion r 88 = memRegion r 56 ∗ memRegion (r + 56#64) 8 ∗ memRegion (r + 64#64) 8 ∗
      memRegion (r + 72#64) 8 ∗ memRegion (r + 80#64) 8 := by
  rw [show (88 : Nat) = 56 + (8 + (8 + (8 + 8))) from rfl, memRegion_split _ 56 _ (by decide),
    region_step _ 56 _ (by decide), region_step _ (56 + 8) _ (by decide),
    region_step _ (56 + 8 + 8) _ (by decide)]

set_option maxHeartbeats 1000000 in
theorem r_out {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : BG) (v : Bool) (σ : RState) (y : KImg V) (φ : Nat) :
    (cuts V K n x R ra t g).Region ((bindersC V K n).Outcome 0 x R ra t) (.out v σ y φ) := by
  xenter hk
  obtain ⟨hfix, hrax, hfull, hrep, hgeo, hext, hφ, hext_pk⟩ := hpre
  have hfix' := hfix
  obtain ⟨hrbp, h14, h15, hdf, hkept, hS, hB, hal, hφn, hφt, hlim, hge, harea, hacc, hrep0, hva, hvb, hd64⟩ := hfix'
  obtain ⟨htr, hlosl, hlim', h16, hfr⟩ := fix_facts V hfix
  have hsl : cStackSlack = 331776 := rfl
  have hrb := s.regs.rbp.toBitVec.isLt
  have hts := t.regs.rsp.toBitVec.isLt
  have hlob := x.lo.isLt
  have hlo : x.lo.toNat ≤ s.regs.rbp.toBitVec.toNat := by lia
  have hbn : (s.regs.rbp.toBitVec + 88#64).toNat = s.regs.rbp.toBitVec.toNat + 88 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; lia
  have hrd : X86WP.RdOK s.regs.rbp.toBitVec 96 := X86WP.RdOK.of_wr hfr
  have ereg : memRegion x.lo ((s.regs.rbp.toBitVec + 88#64).toNat - x.lo.toNat) =
      memRegion x.lo (s.regs.rbp.toBitVec.toNat - x.lo.toNat) ∗ memRegion s.regs.rbp.toBitVec 88 := by
    have e := memRegion_split x.lo (s.regs.rbp.toBitVec.toNat - x.lo.toNat) 88 (by lia)
    rw [show s.regs.rbp.toBitVec.toNat - x.lo.toNat + 88 = (s.regs.rbp.toBitVec + 88#64).toNat - x.lo.toNat by
      rw [hbn]; lia] at e
    rw [e, show x.lo + BitVec.ofNat 64 (s.regs.rbp.toBitVec.toNat - x.lo.toNat) = s.regs.rbp.toBitVec from
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; lia)]
  simp only [OutMem, Pushed]
  xrun hk
  xend
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret V v σ y φ ?_ (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩ hkept
    ⟨hfull, hrax, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
  · show _ = t.regs.rsp.toBitVec + 8#64
    rw [hrbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · exact h14
  · exact h15
  · show _ ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ ((KCells V x.S x.B y ∗ KnotWords x.S x.lim φ x.e ∗ emp ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)
    rw [hrbp, ereg, region88, emp_sepConj]
    have hm' := Satisfies.mono (sepConj_mono_left (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _)))))) hm
    xsep hm'

/-- **The memory behind the epilogue** (after either copy of it): the return cell and the saved words are bytes
again, the frame joins the area below. -/
theorem epi_mem {n : Nat} {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t : MachineData} {g : BG} {y : KImg V} {φ : Nat}
    {s : MachineData} {m : DataMem} (hfix : Fix V n x t g s) (hm : m ⊨ OutMem V x R ra t y φ s) :
    m ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ ((KCells V x.S x.B y ∗ KnotWords x.S x.lim φ x.e ∗ emp ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) := by
  obtain ⟨htr, hlosl, hlim', h16, hfr⟩ := fix_facts V hfix
  have hrbp := hfix.1
  have hlim := hfix.2.2.2.2.2.2.2.2.2.2.1
  have hsl : cStackSlack = 331776 := rfl
  have hrb := s.regs.rbp.toBitVec.isLt
  have hts := t.regs.rsp.toBitVec.isLt
  have hlob := x.lo.isLt
  have hge := hfix.2.2.2.2.2.2.2.2.2.2.2.1
  have hbn : (s.regs.rbp.toBitVec + 88#64).toNat = s.regs.rbp.toBitVec.toNat + 88 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; lia
  have ereg : memRegion x.lo ((s.regs.rbp.toBitVec + 88#64).toNat - x.lo.toNat) =
      memRegion x.lo (s.regs.rbp.toBitVec.toNat - x.lo.toNat) ∗ memRegion s.regs.rbp.toBitVec 88 := by
    have e := memRegion_split x.lo (s.regs.rbp.toBitVec.toNat - x.lo.toNat) 88 (by lia)
    rw [show s.regs.rbp.toBitVec.toNat - x.lo.toNat + 88 = (s.regs.rbp.toBitVec + 88#64).toNat - x.lo.toNat by
      rw [hbn]; lia] at e
    rw [e, show x.lo + BitVec.ofNat 64 (s.regs.rbp.toBitVec.toNat - x.lo.toNat) = s.regs.rbp.toBitVec from
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; lia)]
  simp only [OutMem, Pushed] at hm
  rw [hrbp, ereg, region88, emp_sepConj]
  have hm' := Satisfies.mono (sepConj_mono_left (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _)))))) hm
  xsep hm'

set_option maxHeartbeats 8000000 in
theorem r_inner {k : Nat} (hk : XInfixAt code k) (n : Nat) (hc : Callees V K n) (x : KArgs V HHD) (R : SepProp)
    (ra : Int64) (t : MachineData) (g : BG) (lg : LG V) :
    (cuts V K n x R ra t g).Region ((bindersC V K n).Outcome 0 x R ra t) (.inner lg) := by
  xenter hk
  obtain ⟨hlr, hraxL, hiL, hL1, T1, B1, T2, B2, hv1, hv2, hfull⟩ := hpre
  have hlr' := hlr
  obtain ⟨hfix, hsp, hbz, hlb, h12, hcs, hL, hrep, hgeo, hext, hφ, hext_pk, hlive, hd⟩ := hlr'
  have hfix' := hfix
  obtain ⟨hrbp, h14, h15, hdf, hkept, hS, hB, hal, hφn, hφt, hlim, hge, harea, hacc, hrep0, hva, hvb, hd64⟩ := hfix'
  have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have hB' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  have hacc1 : KAcc V x.S x.B lg.y := hacc.of_geom hgeo
  obtain ⟨⟨-, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc1
  have hwB' : X86WP.RdOK s.regs.r15.toBitVec (4 * lg.y.img.us.length) := hB' ▸ hwB
  have hsl : cStackSlack = 331776 := rfl
  obtain ⟨htr, -, hlr2, h16, hfr⟩ := fix_facts V hfix
  obtain ⟨hwz, hz16, harea', hneed, hslb⟩ := loop_facts V hlr
  have hrd : X86WP.RdOK s.regs.rbp.toBitVec 96 := X86WP.RdOK.of_wr hfr
  have hspb : s.regs.rsp.toBitVec = s.regs.rbx.toBitVec := by rw [hsp]
  have hZ := szOf_ge lg.L
  have hc1 := span_of_viewE hrep.1 hv1
  have hc2 := span_of_viewE hrep.1 hv2
  have hk1 := bv_kids hrep.1.wf hv1
  have hk2 := bv_kids hrep.1.wf hv2
  have hT1 : T1 < 2 ^ 32 := by lia
  have hT2 : T2 < 2 ^ 32 := by lia
  have hB1 : B1 < 2 ^ 32 := by lia
  have hB2 : B2 < 2 ^ 32 := by lia
  have hn1 : (BitVec.ofNat 64 lg.c1).toNat = lg.c1 := by rw [BitVec.toNat_ofNat]; lia
  have hn2 : (BitVec.ofNat 64 lg.c2).toNat = lg.c2 := by rw [BitVec.toNat_ofNat]; lia
  have e1 : lg.y.img.us.getD ((BitVec.ofNat 64 lg.c1).toNat + 2) 0#32 = BitVec.ofNat 32 B1 := by
    rw [hn1]; exact (bv_word hrep.1.arena hv1).2
  have e2 : lg.y.img.us.getD ((BitVec.ofNat 64 lg.c2).toNat + 2) 0#32 = BitVec.ofNat 32 B2 := by
    rw [hn2]; exact (bv_word hrep.1.arena hv2).2
  have hrbxn : s.regs.rbx.toBitVec.toNat + 4 * lg.cs.length < 2 ^ 64 := by
    have := s.regs.rbp.toBitVec.isLt; lia
  have hrsi : s.regs.rbx.toBitVec + s.regs.rax.toBitVec * 4#64 =
      s.regs.rbx.toBitVec + BitVec.ofNat 64 (4 * lg.cs.length) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, hraxL, hcs, hiL]; simp only [BitVec.toNat_ofNat]; lia
  have hcl : s.regs.rax.toBitVec.toNat = lg.cs.length := by rw [hraxL, hcs, hiL]
  simp only [LoopMem, Frame, Pushed, kc_split, kw_split]
  rw [← hS', ← hB']
  xrun hk
  simp only [e1, sw64 hB1]
  xcallK2 (instRevC_meets_of_rangeCK V hc.ir) with
    ({ S := x.S, B := x.B, fe := x.fe, x := lg.y, σ := lg.σ, φ := lg.φ, e := x.e, lo := x.lo,
       lim := x.lim, a := (⟨B1, s.regs.rbx.toBitVec, lg.cs⟩ : IRA) } : KArgs V IRA) (frame := F1)
  case hmem =>
    simp only [kat_unf, kc_split, kw_split]
    rw [← hS', ← hB', hspb]
    xent
  case h14 => exact hS'
  case h15 => exact hB'
  case hregs =>
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨?_, hrsi, hcl, rfl, hrbxn, hk1.2.2.2, hlive⟩
    · show (BitVec.ofNat 64 B1).toNat = B1
      rw [BitVec.toNat_ofNat]; lia
  case hrep => exact hrep
  case hn => show lg.φ ≤ fuelTop; lia
  case htop => show lg.φ ≤ fuelTop; lia
  case hlo => exact hlim
  case hneed => show x.lo.toNat + calleeNeed + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hspb]; exact hneed
  case hacc => exact hacc1
  case hxacc => exact X86WP.RdOK.of_wr (hwz.within (by rw [BitVec.sub_self]; simp; lia))
  case harea => show StackArea x.lo (s.regs.rsp.toBitVec - 8#64); rw [hspb]; exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hspb]; exact hz16
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (by xany2 hm')))
  case hret =>
    intro s1 w1 σ1 y1 φ1 hq1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    dsimp only at hq1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    obtain ⟨hrw1, hlw1⟩ := hres1
    have hacc2 : KAcc V x.S x.B y1 := hacc1.of_geom hgeo1
    obtain ⟨⟨-, hwC, -, -, -⟩, -, -, -, -⟩ := id hacc2
    have hwC' : X86WP.RdOK s.regs.r15.toBitVec (4 * y1.img.us.length) := hB' ▸ hwC
    have hv1' := hext1.viewE? hv1
    have hv2' := hext1.viewE? hv2
    have hc1' := span_of_viewE hrep1.1 hv1'
    have hc2' := span_of_viewE hrep1.1 hv2'
    have e1' : y1.img.us.getD ((BitVec.ofNat 64 lg.c1).toNat + 2) 0#32 = BitVec.ofNat 32 B1 := by
      rw [hn1]; exact (bv_word hrep1.1.arena hv1').2
    have e2' : y1.img.us.getD ((BitVec.ofNat 64 lg.c2).toNat + 2) 0#32 = BitVec.ofNat 32 B2 := by
      rw [hn2]; exact (bv_word hrep1.1.arena hv2').2
    have hrw1' : s1.regs.rax.toBitVec.toNat = w1 := hrw1
    have hlive1 : ∀ c ∈ lg.cs, ShutE σ1.store c.toNat := fun c hc => (hlive c hc).ext hext1
    have hrax1' : BitVec.ofNat 64 w1 = s1.regs.rax.toBitVec := bvn hrw1
    simp only [kat_unf, kc_split, kw_split]
    rw [← hS', ← hB']
    xrun hk
    simp only [e2', sw64 hB2]
    xcallK2 (instRevC_meets_of_rangeCK V hc.ir) with
      ({ S := x.S, B := x.B, fe := x.fe, x := y1, σ := σ1, φ := φ1, e := x.e, lo := x.lo,
         lim := x.lim, a := (⟨B2, s.regs.rbx.toBitVec, lg.cs⟩ : IRA) } : KArgs V IRA) (frame := F2)
    case hmem =>
      simp only [kat_unf, kc_split, kw_split]
      rw [← hS', ← hB', hspb]
      xent
    case h14 => exact hS'
    case h15 => exact hB'
    case hregs =>
      simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨?_, hrsi, hcl, rfl, hrbxn, hk2.2.2.2.ext hext1, hlive1⟩
      · show (BitVec.ofNat 64 B2).toNat = B2
        rw [BitVec.toNat_ofNat]; lia
    case hrep => exact hrep1
    case hn => show φ1 ≤ fuelTop; lia
    case htop => show φ1 ≤ fuelTop; lia
    case hlo => exact hlim
    case hneed => show x.lo.toNat + calleeNeed + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hspb]; exact hneed
    case hacc => exact hacc2
    case hxacc => exact X86WP.RdOK.of_wr (hwz.within (by rw [BitVec.sub_self]; simp; lia))
    case harea => show StackArea x.lo (s.regs.rsp.toBitVec - 8#64); rw [hspb]; exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hspb]; exact hz16
    case hdf => rfl
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (by xany2 hm')))
    case hret =>
      intro s2 w2 σ2 y2 φ2 hq2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
      dsimp only at hq2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
      obtain ⟨hrw2, hlw2⟩ := hres2
      have hacc3 : KAcc V x.S x.B y2 := hacc.of_geom (hgeo.trans (hgeo1.trans hgeo2))
      obtain ⟨⟨-, hwD, -, -, -⟩, -, -, -, -⟩ := id hacc3
      have hwD' : X86WP.RdOK s.regs.r15.toBitVec (4 * y2.img.us.length) := hB' ▸ hwD
      have hdxL : (s.regs.rax.toBitVec + BitVec.ofNat 64 x.a.d).toNat = x.a.d + lg.L := by
        rw [BitVec.toNat_add, hraxL]; simp only [BitVec.toNat_ofNat]; lia
      have hdep : x.a.d + (lg.L - 1) + 1 = x.a.d + lg.L := by lia
      have hfull2 : RunsTo x.σ.store.ctx (full V K n x)
          (defeqBindersInnerH (K x.fe n x.e) g.lam (x.a.d + (lg.L - 1)) w1 w2) σ2 := by
        refine hfull.go ?_ (hext1.trans hext2)
        show (Red.instRevF2 B1 (fvsOf lg.cs) >>= _) lg.σ = _
        rw [RM.bind_ok hq1]
        show (Red.instRevF2 B2 (fvsOf lg.cs) >>= _) σ1 = _
        rw [RM.bind_ok hq2]
      have hfix1 : ∀ s' : MachineData, s'.regs.rbp = s.regs.rbp → s'.regs.r14 = s.regs.r14 →
          s'.regs.r15 = s.regs.r15 → s'.df = false → Kept t s' → Fix V n x t g s' := by
        intro s' f1 f2 f3 f4 f5
        exact ⟨by rw [f1]; exact hrbp, by rw [f2]; exact h14, by rw [f3]; exact h15, f4, f5, hS, hB, hal, hφn,
          hφt, hlim, hge, harea, hacc, hrep0, hva, hvb, hd64⟩
      have hcsZ : 4 * lg.cs.length ≤ szOf lg.L := by lia
      have hloB : x.lo.toNat ≤ s.regs.rbx.toBitVec.toNat := by lia
      simp only [kat_unf, kc_split, kw_split]
      rw [← hS', ← hB']
      xrun hk
      xcallK2 hc.knot.defeq with
        ({ x with x := y2, σ := σ2, φ := φ2, a := (⟨w1, w2, x.a.d + lg.L⟩ : HHD) } : KArgs V HHD) (frame := F3)
      case hmem =>
        simp only [kat_unf, kc_split, kw_split]
        rw [← hS', ← hB', hspb]
        xent
      case h14 => exact hS'
      case h15 => exact hB'
      case hregs => exact (show _ ∧ _ ∧ _ ∧ _ ∧ _ from ⟨hrw1, hrw2, hdxL, hlw1.ext hext2, hlw2⟩)
      case hrep => exact hrep2
      case hn => show φ2 ≤ n; lia
      case htop => show φ2 ≤ fuelTop; lia
      case hlo => exact hlim
      case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hspb]; lia
      case hacc => exact hacc3
      case hxacc => trivial
      case harea => show StackArea x.lo (s.regs.rsp.toBitVec - 8#64); rw [hspb]; exact harea'
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hspb]; exact hz16
      case hdf => rfl
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (by xany2 hm')))
      case hret =>
        intro s3 v3 σ3 y3 φ3 hq3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        dsimp only at hq3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        have hq3' : (K x.fe n x.e).defeq (x.a.d + (lg.L - 1) + 1) w1 w2 σ2 = .ok (v3, σ3) := by
          rw [hdep]; exact hq3
        have hrv : s3.regs.rax.toBitVec = BitVec.ofNat 64 v3.toNat := (bvn hres3).symm
        have hG3 : KGeom V x.x y3 := hgeo.trans (hgeo1.trans (hgeo2.trans hgeo3))
        have hX3 : ExtC x.σ.store σ3.store := hext.snoc (hext1.trans (hext2.trans hext3))
        have hX3_pk := (KPadsKept.transC hext (.of_ext (hext1.trans (hext2.trans hext3))) hext_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 (hext2.trans hext3) hext1_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 hext3 hext2_pk hext3_pk)))
        simp only [kat_unf, kc_split, kw_split]
        rw [← hS', ← hB']
        xrun hk
        ·
          have hz0 : (BitVec.setWidth 32 s3.regs.rax.toBitVec == 0#32) = false := ‹_›
          have htag : BitVec.ofNat 64 (tagB g.lam) = 6#64 := ‹_›
          have hgl : g.lam = true := by
            cases hlam : g.lam
            · rw [hlam] at htag; exact absurd htag (by decide)
            · rfl
          have hv3 : v3 = true := by
            cases hv : v3
            · rw [hv] at hrv
              first
              | simp [hrv] at hz0
              | (rw [hrv] at hz0; exact absurd hz0 (by decide))
            · rfl
          subst hv3
          xcallK2 hc.knot.infer with
            ({ x with x := y3, σ := σ3, φ := φ3, a := (⟨w1, false, x.a.d + lg.L⟩ : HFD) } : KArgs V HFD)
            (frame := F4)
          case hmem =>
            simp only [kat_unf, kc_split, kw_split]
            rw [← hS', ← hB', hspb]
            xent
          case h14 => exact hS'
          case h15 => exact hB'
          case hregs => exact (show _ ∧ _ ∧ _ ∧ _ from ⟨hrw1, rfl, hdxL, hlw1.ext (hext2.trans hext3)⟩)
          case hrep => exact hrep3
          case hn => show φ3 ≤ n; lia
          case htop => show φ3 ≤ fuelTop; lia
          case hlo => exact hlim
          case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hspb]; lia
          case hacc => exact hacc.of_geom hG3
          case hxacc => trivial
          case harea => show StackArea x.lo (s.regs.rsp.toBitVec - 8#64); rw [hspb]; exact harea'
          case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hspb]; exact hz16
          case hdf => rfl
          case hend =>
            intro ra' a' s' hg' hm'
            exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (by xany2 hm')))
          case hret =>
            intro s4 u1 σ4 y4 φ4 hq4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
            dsimp only at hq4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
            obtain ⟨hru1, hlu1⟩ := hres4
            have hi1 : (K x.fe n x.e).infer (x.a.d + (lg.L - 1) + 1) w1 σ3 = .ok (u1, σ4) := by
              rw [hdep]; simpa using hq4
            have hG4 : KGeom V x.x y4 := hG3.trans hgeo4
            have hX4 : ExtC x.σ.store σ4.store := hX3.snoc hext4
            have hX4_pk := (KPadsKept.transC hX3 (.of_ext hext4) hX3_pk hext4_pk)
            have hacc4 : KAcc V x.S x.B y4 := hacc.of_geom hG4
            obtain ⟨⟨-, hwE, -, -, -⟩, -, -, -, -⟩ := id hacc4
            have hwE' : X86WP.RdOK s.regs.r15.toBitVec (4 * y4.img.us.length) := hB' ▸ hwE
            simp only [kat_unf, kc_split, kw_split]
            rw [← hS', ← hB']
            xrun hk
            xcallK2 hc.knot.infer with
              ({ x with x := y4, σ := σ4, φ := φ4, a := (⟨w2, false, x.a.d + lg.L⟩ : HFD) } : KArgs V HFD)
              (frame := F5)
            case hmem =>
              simp only [kat_unf, kc_split, kw_split]
              rw [← hS', ← hB', hspb]
              xent
            case h14 => exact hS'
            case h15 => exact hB'
            case hregs =>
              exact (show _ ∧ _ ∧ _ ∧ _ from ⟨hrw2, rfl, hdxL, hlw2.ext (hext3.trans hext4)⟩)
            case hrep => exact hrep4
            case hn => show φ4 ≤ n; lia
            case htop => show φ4 ≤ fuelTop; lia
            case hlo => exact hlim
            case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hspb]; lia
            case hacc => exact hacc4
            case hxacc => trivial
            case harea => show StackArea x.lo (s.regs.rsp.toBitVec - 8#64); rw [hspb]; exact harea'
            case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hspb]; exact hz16
            case hdf => rfl
            case hend =>
              intro ra' a' s' hg' hm'
              exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (by xany2 hm')))
            case hret =>
              intro s5 u2 σ5 y5 φ5 hq5 hres5 hrep5 hgeo5 hext5 hφ5 hext5_pk
              dsimp only at hq5 hres5 hrep5 hgeo5 hext5 hφ5 hext5_pk
              obtain ⟨hru2, hlu2⟩ := hres5
              have hi2 : (K x.fe n x.e).infer (x.a.d + (lg.L - 1) + 1) w2 σ4 = .ok (u2, σ5) := by
                rw [hdep]; simpa using hq5
              have hG5 : KGeom V x.x y5 := hG4.trans hgeo5
              have hX5 : ExtC x.σ.store σ5.store := hX4.snoc hext5
              have hX5_pk := (KPadsKept.transC hX4 (.of_ext hext5) hX4_pk hext5_pk)
              have hacc5 : KAcc V x.S x.B y5 := hacc.of_geom hG5
              obtain ⟨⟨-, hwF, -, -, -⟩, -, -, -, -⟩ := id hacc5
              have hwF' : X86WP.RdOK s.regs.r15.toBitVec (4 * y5.img.us.length) := hB' ▸ hwF
              simp only [kat_unf, kc_split, kw_split]
              rw [← hS', ← hB']
              xrun hk
              xcallK2 hc.knot.defeq with
                ({ x with x := y5, σ := σ5, φ := φ5, a := (⟨u1, u2, x.a.d + lg.L⟩ : HHD) } : KArgs V HHD)
                (frame := F6)
              case hmem =>
                simp only [kat_unf, kc_split, kw_split]
                rw [← hS', ← hB', hspb]
                xent
              case h14 => exact hS'
              case h15 => exact hB'
              case hregs =>
                exact (show _ ∧ _ ∧ _ ∧ _ ∧ _ from
                  ⟨hru1, hru2, hdxL, hlu1.ext hext5, hlu2⟩)
              case hrep => exact hrep5
              case hn => show φ5 ≤ n; lia
              case htop => show φ5 ≤ fuelTop; lia
              case hlo => exact hlim
              case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hspb]; lia
              case hacc => exact hacc5
              case hxacc => trivial
              case harea => show StackArea x.lo (s.regs.rsp.toBitVec - 8#64); rw [hspb]; exact harea'
              case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hspb]; exact hz16
              case hdf => rfl
              case hend =>
                intro ra' a' s' hg' hm'
                exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (by xany2 hm')))
              case hret =>
                intro s6 v6 σ6 y6 φ6 hq6 hres6 hrep6 hgeo6 hext6 hφ6 hext6_pk
                dsimp only at hq6 hres6 hrep6 hgeo6 hext6 hφ6 hext6_pk
                have hq6' : (K x.fe n x.e).defeq (x.a.d + (lg.L - 1) + 1) u1 u2 σ5 = .ok (v6, σ6) := by
                  rw [hdep]; exact hq6
                simp only [kat_unf, kc_split, kw_split]
                rw [← hS', ← hB']
                xrun hk
                xend
                refine ConLecheX86.F2.Prove.F7.rmC.out_ret V v6 (putCtx σ6 x.σ.store.ctx) y6 φ6 ?_ (by first | rfl | exact hdf)
                  ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ⟨?_, hres6, hc.free.rep _ hrep6, hG5.trans hgeo6, (hX5.snoc hext6).back, by lia,
                    (show KPadsKept x.σ.store σ6.store x.x.img y6.img from KPadsKept.transC hX5 (.of_ext hext6) hX5_pk hext6_pk)⟩ (epi_mem V (ra := ra) hfix ?_)
                · show _ = t.regs.rsp.toBitVec + 8#64
                  rw [hrbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
                · rw [hgl] at hfull2
                  exact hfull2.done (inner_lam hq3' hi1 hi2 hq6') (hext3.trans (hext4.trans (hext5.trans hext6)))
                · show m ⊨ OutMem V x R ra t y6 φ6 _
                  refine inner_out V (g := g) (lg := ⟨lg.L, lg.i, lg.c1, lg.c2, σ6, y6, φ6, lg.cs⟩)
                    (w := (s.regs.rbp.toBitVec + 32#64) ↦₆₄ s4.regs.rax.toBitVec)
                    (w40 := (s.regs.rbp.toBitVec + 40#64) ↦₆₄ s2.regs.rax.toBitVec)
                    (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _) hbz hcsZ hloB ?_
                  simp only [Frame, Pushed, kc_split, kw_split]
                  rw [← hS', ← hB']
                  rw [hspb] at hm
                  xsep hm

        ·
          have hz0 : BitVec.setWidth 32 s3.regs.rax.toBitVec = 0#32 := ‹_›
          have hv3 : v3 = false := by
            cases hv : v3
            · rfl
            · rw [hv] at hrv
              first
              | simp [hrv] at hz0
              | (rw [hrv] at hz0; exact absurd hz0 (by decide))
          subst hv3
          xcut (.out false (putCtx σ3 x.σ.store.ctx) y3 φ3)
          · exact ⟨hfix1 _ rfl rfl rfl rfl hkept, rfl, hfull2.done (inner_false hq3') hext3, hc.free.rep _ hrep3, hG3, hX3.back,
              by lia, hX3_pk⟩
          · show m ⊨ OutMem V x R ra t y3 φ3 _
            refine inner_out V (g := g) (lg := ⟨lg.L, lg.i, lg.c1, lg.c2, σ3, y3, φ3, lg.cs⟩)
              (w := (s.regs.rbp.toBitVec + 32#64) ↦₆₄ s1.regs.rax.toBitVec)
              (w40 := (s.regs.rbp.toBitVec + 40#64) ↦₆₄ s2.regs.rax.toBitVec)
              (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _) hbz hcsZ hloB ?_
            simp only [Frame, Pushed, kc_split, kw_split]
            rw [← hS', ← hB']
            rw [hspb] at hm
            xsep hm
        ·
          have hz0 : (BitVec.setWidth 32 s3.regs.rax.toBitVec == 0#32) = false := ‹_›
          have htag : (BitVec.ofNat 64 (tagB g.lam) == 6#64) = false := ‹_›
          have hgl : g.lam = false := by
            cases hlam : g.lam
            · rfl
            · rw [hlam] at htag; exact absurd htag (by decide)
          have hv3 : v3 = true := by
            cases hv : v3
            · rw [hv] at hrv
              first
              | simp [hrv] at hz0
              | (rw [hrv] at hz0; exact absurd hz0 (by decide))
            · rfl
          subst hv3
          xend
          refine ConLecheX86.F2.Prove.F7.rmC.out_ret V true (putCtx σ3 x.σ.store.ctx) y3 φ3 ?_ (by first | rfl | exact hdf)
            ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ⟨?_, by first | rfl | decide, hc.free.rep _ hrep3, hG3, hX3.back, by lia, hX3_pk⟩
            (epi_mem V (ra := ra) hfix ?_)
          · show _ = t.regs.rsp.toBitVec + 8#64
            rw [hrbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          · rw [hgl] at hfull2
            exact hfull2.done (inner_pi hq3') hext3
          · show m ⊨ OutMem V x R ra t y3 φ3 _
            refine inner_out V (g := g) (lg := ⟨lg.L, lg.i, lg.c1, lg.c2, σ3, y3, φ3, lg.cs⟩)
              (w := (s.regs.rbp.toBitVec + 32#64) ↦₆₄ s1.regs.rax.toBitVec)
              (w40 := (s.regs.rbp.toBitVec + 40#64) ↦₆₄ s2.regs.rax.toBitVec)
              (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _) hbz hcsZ hloB ?_
            simp only [Frame, Pushed, kc_split, kw_split]
            rw [← hS', ← hB']
            rw [hspb] at hm
            xsep hm

/-! ## The composition: `defeq_binders` meets its contract -/

end ConLecheX86.F2.Prove.F7.Binders
