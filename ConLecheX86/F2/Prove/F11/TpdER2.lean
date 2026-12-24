import ConLecheX86.F2.Prove.F11.TpdEForm
import ConLecheX86.F2.Prove.F11.TpdR2
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DmatchTcmEC
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.PartKLend
import ConLecheX86.F2.Prove.F11.TpdForm
import ConLecheX86.F2.Prove.F11.TpdModel
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.PartTpd
noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.PartTpd

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.TargetParamsDefeq
open ConLecheX86.Prove.F11.TargetParamsDefeq (Args cells regs acc sig)
open ConLecheX86.Prove.F11.Code.IbTargetParamsDefeq (code)
open ConLecheX86.F2.Prove.F11.Dmatch.TcmEC (tpdEC)

variable (T : TierI) [XHost]

set_option linter.unusedVariables false in
set_option maxHeartbeats 8000000 in
theorem r_c4E {k : Nat} (hk : XInfixAt code k) (nd nh nr nc : Nat)
    (hnh : 128 + nh ≤ nd) (hnr : 128 + nr ≤ nd) (hnc : 128 + nc ≤ nd)
    (hna : 128 + TargetAbs.taNeed ≤ nd) (hnd : 120 ≤ nd)
    (hhlb : (hlbInK T nh).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hfr : (fvarRangeK T nr).Meets 0 (Kraken.Labels.label! "ib_fvar_range"))
    (hrc : (replaceCanonK T nc).Meets 0 (Kraken.Labels.label! "ib_replace_fvars"))
    (habs : (ConLecheX86.F2.Prove.F11.TargetAbs.targetAbsK T).Meets 0 (Kraken.Labels.label! "ib_target_abs"))
    (hinf : (inferC T.V T.K fuelTop).Meets 0 (Kraken.Labels.label! "infer"))
    (hdq : (defeqC T.V T.K fuelTop).Meets 0 (Kraken.Labels.label! "defeq"))
    (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cutsE T nd a R ra t).Region ((tpdEC T nd).Outcome 0 a R ra t) (.cut4 g) := by
  xenter hk
  obtain ⟨hpre, henv⟩ := hpre
  obtain ⟨hfr, hrbp, hi, howe⟩ := hpre
  obtain ⟨htsp, hrbx, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, htm,
    hrep, hgeo, hka, hext, hφ, hext_pk⟩ := id hfr
  obtain ⟨-, -, hregs, -, hφt, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka0, hra, hxacc, harea⟩ := id hacc
  rw [hs0] at hneed harea
  refine ConLecheX86.Prove.F11.PartTpd.R2.wpS_entD (ConLecheX86.F2.Prove.F11.PartTpd.R2.memF_open T a R ra t g _ _ g.tm) ?_
  refine ConLecheX86.Prove.F11.PartTpd.R2.wpS_sepEx fun L => ?_
  obtain ⟨dv, pv, ev⟩ := L
  refine ConLecheX86.Prove.F11.PartTpd.R2.wpS_pure0 fun hL => ?_
  obtain ⟨⟨htmok, hmrd⟩, ⟨hdv, hdrd⟩, ⟨hpv, hprd⟩, ⟨hev, herd⟩⟩ := id hL
  have hdl : dv.length = a.a.M.ds.length := by rw [← hdv, List.length_map]
  have hel : ev.length = a.a.eds.length := by rw [← hev, List.length_map]
  have hi1 : s.regs.rbp.toBitVec.toNat < dv.length := by
    rw [hrbp, hdl]; exact Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)
  have hi2 : s.regs.rbp.toBitVec.toNat < ev.length := by
    rw [hrbp, hel]; exact Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)
  simp only [ConLecheX86.F2.Prove.F11.PartTpd.R2.MemF, ConLecheX86.F2.Prove.F11.PartTpd.R2.argO, frameCells]
  rw [← hrbx, ← hr12, ConLecheX86.Prove.F9.words32RO_splitB (tmDs g.tm) s.regs.rbp.toBitVec dv hi1,
    ConLecheX86.Prove.F9.words32RO_splitB a.a.edsA s.regs.rbp.toBitVec ev hi2]
  have htl : g.tm.length = 8 := htmok.len
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs120 : s.regs.rsp.toBitVec.toNat + 120 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 120) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := t.regs.rsp.toBitVec.isLt
    have := harea.2.1
    lia
  have hts : t.regs.rsp.toBitVec - 120#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 120) (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 120 = s.regs.rsp.toBitVec from hts] at hsr hsw
  obtain ⟨hpard, hmsrd, hhard⟩ := id hxacc
  rw [← hrbx] at hmrd
  rw [← hr12] at hpard
  have hharea : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 128) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 128 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  obtain ⟨-, -, -, -, -, hshape, hhvk, hlhv, hlpf, hlds, hleds⟩ := id hregs
  have hpfl : pv.length = a.a.M.pfvs.length := by rw [← hpv, List.length_map]
  have hpf32 : a.a.M.pfvs.length < 2 ^ 32 := by rw [← htmok.npfvs]; exact BitVec.isLt _
  have hiA : g.i < a.a.M.ds.length := Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)
  have hiB : g.i < a.a.eds.length := Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)
  have hlA : LiveE g.σ.store (pairA a.a g.i) := by
    rw [pairA, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiA, Option.getD_some]; exact (hlds _ (List.getElem_mem hiA)).ext hext
  have hlB0 : LiveE a.σ.store (pairB a.a g.i) := by
    rw [pairB, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiB, Option.getD_some]; exact hleds _ (List.getElem_mem hiB)
  have hhl : a.a.hdr.length = 9 := hshape.1
  xrun hk
  xcallKL2 T.cells_noRO hrc with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim,
      (⟨s.regs.rsp.toBitVec, mapWords a.a g.tm, pv, pairA a.a g.i⟩ : RfcArgs)⟩ : KArgs T.V RfcArgs)
    (s.regs.rsp.toBitVec ↦₆₄* mapWords a.a g.tm) (s.regs.rsp.toBitVec ↦₆₄ᵣ* mapWords a.a g.tm)
    (tmPfvs g.tm ↦₃₂ᵣ* pv) (frame := F1)
  case hl => exact Lends.pointsToWords64 _ _
  case hx => exact entails_refl _
  case hdup => exact Lend.dup (roPlain_words32RO _ _)
  case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt]; xent
  case h14 => show s.regs.r14.toBitVec = a.S; rw [h14]; exact hS
  case h15 => show s.regs.r15.toBitVec = a.B; rw [h15]; exact hB
  case hregs =>
    refine ⟨rfl, ?_, hlA, ?_, ?_⟩
    · show (BitVec.setWidth 64 (dv.getD s.regs.rbp.toBitVec.toNat 0#32)).toNat = pairA a.a g.i
      rw [ConLecheX86.Prove.F11.PartTpd.R2.zx_toNat, ConLecheX86.Prove.F11.PartTpd.R2.getD_toNat hdv, hrbp]
    · intro v hv
      have : v.toNat ∈ a.a.M.pfvs := by rw [← hpv]; exact List.mem_map_of_mem hv
      exact (hlpf _ this).ext hext
    · refine ⟨rfl, rfl, ?_⟩
      show (BitVec.ofNat 64 a.a.M.pfvs.length).toNat = pv.length
      rw [BitVec.toNat_ofNat, hpfl]; lia
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφt
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nc + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hacc => exact hka
  case hxacc =>
    refine ⟨RdOK.within hsr (by simp [mapWords]), hprd⟩
  case harea => exact hharea
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl ?_)
    refine ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · (have h0 := hm'; repeat (first | with_reducible exact h0 | replace h0 := any_absorb h0))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    have hrep1' : KRep T.V a.fe x1 σ1 := hrep1
    have hgeo1' : KGeom T.V g.x x1 := hgeo1
    have hext1' : g.σ.store.Ext σ1.store := hext1
    have hext1'_pk := hext1_pk
    have hφ1' : φ1 ≤ g.φ := hφ1
    have hr1 : s1.regs.rax.toBitVec.toNat = v1 := hres1.1
    have hl1 : LiveE σ1.store v1 := hres1.2
    have hv1 : v1 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1'.1.wf2 hl1
    have hka1 : KAcc T.V a.S a.B x1 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo1'
    have hM1 : @targetCanonParamsF2 RState T.I a.a.M.pfvs (pairA a.a g.i) g.σ = .ok (v1, σ1) := by
      rw [← hpv]; exact hm1
    have hk32 : a.a.p.k < 2 ^ 32 := by rw [← hshape.2.1]; exact BitVec.isLt _
    xrun hk
    xcallKL2 T.cells_noRO habs with (⟨a.S, a.B, a.fe, x1, σ1, φ1, false, a.lo, a.lim,
        (⟨v1, a.a.p, a.a.lv, s.regs.r12.toBitVec, a.a.hdr, a.a.msw, a.a.hA, a.a.hv⟩ : TargetAbs.TaK)⟩ :
          KArgs T.V TargetAbs.TaK)
      (IbList a.a.hA a.a.hv) (a.a.hA ↦₃₂ᵣ* a.a.hv)
      ((s.regs.r12.toBitVec ↦₆₄ᵣ* a.a.hdr) ∗ (shMembers a.a.hdr ↦₆₄ᵣ* a.a.msw)) (frame := F2)
    case hl => exact lends_words32 _ _
    case hx => simp only [TargetAbs.taSig, TargetAbs.TaK.cells, TargetAbs.ShapeCells]; xent
    case hdup => exact Lend.dup ((ROPlain.pointsToWords64RO _ _).sepConj (ROPlain.pointsToWords64RO _ _))
    case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt]; xent
    case h14 => show s.regs.r14.toBitVec = a.S; rw [h14]; exact hS
    case h15 => show s.regs.r15.toBitVec = a.B; rw [h15]; exact hB
    case hregs =>
      refine ⟨?_, rfl, rfl, ?_, hl1, hshape, (show a.a.hv.length < 2 ^ 60 by lia), ?_⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = v1
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hr1, Nat.mod_eq_of_lt hv1]
        exact Nat.mod_eq_of_lt (by lia)
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0))).toNat = a.a.hv.length
        rw [BitVec.ushiftRight_zero, ConLecheX86.Prove.F11.PartTpd.R2.zx_toNat, hhvk]; exact hshape.2.1
      · intro c hc
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hc
        exact (hlhv v hv).ext (hext.trans hext1')
    case hrep => exact hrep1'
    case hn => exact Nat.le_trans (Nat.le_trans hφ1' hφ) hφt
    case htop => exact Nat.le_trans (Nat.le_trans hφ1' hφ) hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + TargetAbs.taNeed + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact hka1
    case hxacc => exact ⟨hpard, hmsrd, hhard⟩
    case harea => exact hharea
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl ?_)
      refine ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · (have h0 := hm'; repeat (first | with_reducible exact h0 | replace h0 := any_absorb h0))
    case hret =>
      intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      have hrep2' : KRep T.V a.fe x2 σ2 := hrep2
      have hgeo2' : KGeom T.V x1 x2 := hgeo2
      have hext2' : σ1.store.Ext σ2.store := hext2
      have hext2'_pk := hext2_pk
      have hφ2' : φ2 ≤ φ1 := hφ2
      have hr2 : s2.regs.rax.toBitVec.toNat = v2 := hres2.1
      have hl2 : LiveE σ2.store v2 := hres2.2
      have hv2 : v2 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep2'.1.wf2 hl2
      have hka2 : KAcc T.V a.S a.B x2 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hka1 hgeo2'
      have hM2 : @targetAbsF2 RState T.I a.a.p.memberNames a.a.lv (IbList.hs a.a.hv) v1 σ1 = .ok (v2, σ2) := hm2
      have hX2 : g.σ.store.Ext σ2.store := hext1'.trans hext2'
      have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1' hext2' hext1'_pk hext2'_pk)
      have hlB : LiveE σ2.store (pairB a.a g.i) := hlB0.ext (hext.trans hX2)
      xrun hk
      xcallKL2 T.cells_noRO hrc with (⟨a.S, a.B, a.fe, x2, σ2, φ2, false, a.lo, a.lim,
          (⟨s.regs.rsp.toBitVec, mapWords a.a g.tm, pv, pairB a.a g.i⟩ : RfcArgs)⟩ : KArgs T.V RfcArgs)
        (s.regs.rsp.toBitVec ↦₆₄* mapWords a.a g.tm) (s.regs.rsp.toBitVec ↦₆₄ᵣ* mapWords a.a g.tm)
        (tmPfvs g.tm ↦₃₂ᵣ* pv) (frame := F3)
      case hl => exact Lends.pointsToWords64 _ _
      case hx => exact entails_refl _
      case hdup => exact Lend.dup (roPlain_words32RO _ _)
      case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt]; xent
      case h14 => show s.regs.r14.toBitVec = a.S; rw [h14]; exact hS
      case h15 => show s.regs.r15.toBitVec = a.B; rw [h15]; exact hB
      case hregs =>
        refine ⟨rfl, ?_, hlB, ?_, ?_⟩
        · show (BitVec.setWidth 64 (ev.getD s.regs.rbp.toBitVec.toNat 0#32)).toNat = pairB a.a g.i
          rw [ConLecheX86.Prove.F11.PartTpd.R2.zx_toNat, ConLecheX86.Prove.F11.PartTpd.R2.getD_toNat hev, hrbp]
        · intro v hv
          have : v.toNat ∈ a.a.M.pfvs := by rw [← hpv]; exact List.mem_map_of_mem hv
          exact (hlpf _ this).ext (hext.trans hX2)
        · refine ⟨rfl, rfl, ?_⟩
          show (BitVec.ofNat 64 a.a.M.pfvs.length).toNat = pv.length
          rw [BitVec.toNat_ofNat, hpfl]; lia
      case hrep => exact hrep2'
      case hn => exact Nat.le_trans (Nat.le_trans (Nat.le_trans hφ2' hφ1') hφ) hφt
      case htop => exact Nat.le_trans (Nat.le_trans (Nat.le_trans hφ2' hφ1') hφ) hφt
      case hlo => exact hlim
      case hneed => show a.lo.toNat + nc + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hacc => exact hka2
      case hxacc => exact ⟨RdOK.within hsr (by simp [mapWords]), hprd⟩
      case harea => exact hharea
      case hal => exact hal0
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl ?_)
        refine ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · (have h0 := hm'; repeat (first | with_reducible exact h0 | replace h0 := any_absorb h0))
      case hret =>
        intro s3 v3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        simp only [ConLecheX86.F2.Prove.F7.KAt]
        have hrep3' : KRep T.V a.fe x3 σ3 := hrep3
        have hgeo3' : KGeom T.V x2 x3 := hgeo3
        have hext3' : σ2.store.Ext σ3.store := hext3
        have hext3'_pk := hext3_pk
        have hφ3' : φ3 ≤ φ2 := hφ3
        have hr3 : s3.regs.rax.toBitVec.toNat = v3 := hres3.1
        have hl3 : LiveE σ3.store v3 := hres3.2
        have hv3 : v3 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep3'.1.wf2 hl3
        have hka3 : KAcc T.V a.S a.B x3 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hka2 hgeo3'
        have hM3 : @targetCanonParamsF2 RState T.I a.a.M.pfvs (pairB a.a g.i) σ2 = .ok (v3, σ3) := by
          rw [← hpv]; exact hm3
        have hX3 : g.σ.store.Ext σ3.store := hX2.trans hext3'
        have hX3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3' hX2_pk hext3'_pk)
        xrun hk
        xcallKL2 T.cells_noRO habs with (⟨a.S, a.B, a.fe, x3, σ3, φ3, false, a.lo, a.lim,
            (⟨v3, a.a.p, a.a.lv, s.regs.r12.toBitVec, a.a.hdr, a.a.msw, a.a.hA, a.a.hv⟩ : TargetAbs.TaK)⟩ :
              KArgs T.V TargetAbs.TaK)
          (IbList a.a.hA a.a.hv) (a.a.hA ↦₃₂ᵣ* a.a.hv)
          ((s.regs.r12.toBitVec ↦₆₄ᵣ* a.a.hdr) ∗ (shMembers a.a.hdr ↦₆₄ᵣ* a.a.msw)) (frame := F4)
        case hl => exact lends_words32 _ _
        case hx => simp only [TargetAbs.taSig, TargetAbs.TaK.cells, TargetAbs.ShapeCells]; xent
        case hdup => exact Lend.dup ((ROPlain.pointsToWords64RO _ _).sepConj (ROPlain.pointsToWords64RO _ _))
        case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt]; xent
        case h14 => show s.regs.r14.toBitVec = a.S; rw [h14]; exact hS
        case h15 => show s.regs.r15.toBitVec = a.B; rw [h15]; exact hB
        case hregs =>
          refine ⟨?_, rfl, rfl, ?_, hl3, hshape, (show a.a.hv.length < 2 ^ 60 by lia), ?_⟩
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)).toNat = v3
            rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hr3, Nat.mod_eq_of_lt hv3]
            exact Nat.mod_eq_of_lt (by lia)
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0))).toNat = a.a.hv.length
            rw [BitVec.ushiftRight_zero, ConLecheX86.Prove.F11.PartTpd.R2.zx_toNat, hhvk]; exact hshape.2.1
          · intro c hc
            obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hc
            exact (hlhv v hv).ext (hext.trans hX3)
        case hrep => exact hrep3'
        case hn => exact Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans hφ3' hφ2') hφ1') hφ) hφt
        case htop => exact Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans hφ3' hφ2') hφ1') hφ) hφt
        case hlo => exact hlim
        case hneed => show a.lo.toNat + TargetAbs.taNeed + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
        case hacc => exact hka3
        case hxacc => exact ⟨hpard, hmsrd, hhard⟩
        case harea => exact hharea
        case hal => exact hal0
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl ?_)
          refine ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_
          · rw [F7.callEntry_r14]; exact h14
          · rw [F7.callEntry_r15]; exact h15
          · (have h0 := hm'; repeat (first | with_reducible exact h0 | replace h0 := any_absorb h0))
        case hret =>
          intro s4 v4 σ4 x4 φ4 hm4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
          simp only [ConLecheX86.F2.Prove.F7.KAt]
          have hrep4' : KRep T.V a.fe x4 σ4 := hrep4
          have hgeo4' : KGeom T.V x3 x4 := hgeo4
          have hext4' : σ3.store.Ext σ4.store := hext4
          have hext4'_pk := hext4_pk
          have hφ4' : φ4 ≤ φ3 := hφ4
          have hr4 : s4.regs.rax.toBitVec.toNat = v4 := hres4.1
          have hM4 : @targetAbsF2 RState T.I a.a.p.memberNames a.a.lv (IbList.hs a.a.hv) v3 σ3 = .ok (v4, σ4) := hm4
          have hG : KGeom T.V g.x x4 := ((hgeo1'.trans hgeo2').trans hgeo3').trans hgeo4'
          have hX4 : g.σ.store.Ext σ4.store := hX3.trans hext4'
          have hX4_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX3 hext4' hX3_pk hext4'_pk)
          have hΦ : φ4 ≤ a.φ := Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans hφ4' hφ3') hφ2') hφ1') hφ
          have howe' := ConLecheX86.F2.Prove.F11.PartTpd.R2.owe_c6 T hM1 hM2 hM3 hM4 howe
          have hv2e : BitVec.ofNat 64 v2 = s2.regs.rax.toBitVec := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ofNat, hr2]; lia
          xrun hk
          xcut (.cut6 ⟨g.i, σ4, x4, φ4, g.tm⟩ v2 v4)
          refine And.intro ?_ (Eq.trans hG.2.2.1 henv)
          · refine ⟨⟨⟨htsp, hrbx, hr12, hr13, h14, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, htm,
              hrep4', ?_, ?_, hext.trans hX4, hΦ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hX4 hext_pk hX4_pk)⟩, hrbp, hi, howe'⟩, hr4, hl2.ext (hext3'.trans hext4'),
              hres4.2⟩
            · exact ConLecheX86.F2.Prove.F11.PartTpd.R2.igeom_trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hG)
            · exact ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hG
          · show m ⊨ ConLecheX86.F2.Prove.F11.PartTpd.R2.MemF T a R ra t ⟨g.i, σ4, x4, φ4, g.tm⟩ s.regs.rsp.toBitVec
              (frameCellsA a.a g.tm s.regs.rsp.toBitVec v2) (argCells T a g.tm)
            refine Satisfies.mono (ConLecheX86.F2.Prove.F11.PartTpd.R2.memF_close T a R ra t _ _ _ g.tm (dv, pv, ev) hL) ?_
            simp only [ConLecheX86.F2.Prove.F11.PartTpd.R2.MemF, ConLecheX86.F2.Prove.F11.PartTpd.R2.argO, frameCellsA]
            rw [← hrbx, ← hr12, ConLecheX86.Prove.F9.words32RO_splitB (tmDs g.tm) s.regs.rbp.toBitVec dv hi1,
              ConLecheX86.Prove.F9.words32RO_splitB a.a.edsA s.regs.rbp.toBitVec ev hi2, hv2e]
            xsep hm
          · lia

set_option linter.unusedVariables false in
set_option maxHeartbeats 8000000 in
/-- The region `__c6 → __next / __false`: the syntactic test, then `infer a'`, `infer b'` and `defeq a' b'`. -/
theorem r_c6E {k : Nat} (hk : XInfixAt code k) (nd nh nr nc : Nat)
    (hnh : 128 + nh ≤ nd) (hnr : 128 + nr ≤ nd) (hnc : 128 + nc ≤ nd)
    (hna : 128 + TargetAbs.taNeed ≤ nd) (hnd : 120 ≤ nd)
    (hhlb : (hlbInK T nh).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hfr : (fvarRangeK T nr).Meets 0 (Kraken.Labels.label! "ib_fvar_range"))
    (hrc : (replaceCanonK T nc).Meets 0 (Kraken.Labels.label! "ib_replace_fvars"))
    (habs : (ConLecheX86.F2.Prove.F11.TargetAbs.targetAbsK T).Meets 0 (Kraken.Labels.label! "ib_target_abs"))
    (hinf : (inferC T.V T.K fuelTop).Meets 0 (Kraken.Labels.label! "infer"))
    (hdq : (defeqC T.V T.K fuelTop).Meets 0 (Kraken.Labels.label! "defeq"))
    (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (aH bH : Handle) :
    (cutsE T nd a R ra t).Region ((tpdEC T nd).Outcome 0 a R ra t) (.cut6 g aH bH) := by
  xenter hk
  obtain ⟨hpre, henv⟩ := hpre
  obtain ⟨⟨hfr, hrbp, hi, howe⟩, hrax, haL, hbL⟩ := hpre
  obtain ⟨htsp, hrbx, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, htm,
    hrep, hgeo, hka, hext, hφ, hext_pk⟩ := id hfr
  obtain ⟨-, -, hregs, -, hφt, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka0, hra, hxacc, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs120 : s.regs.rsp.toBitVec.toNat + 120 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 120) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := t.regs.rsp.toBitVec.isLt
    have := harea.2.1
    lia
  have hts : t.regs.rsp.toBitVec - 120#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 120) (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 120 = s.regs.rsp.toBitVec from hts] at hsr hsw
  have hharea : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 128) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 128 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have ha32 : @LT.lt Nat _ aH (2 ^ 32) := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 haL
  have hb32 : @LT.lt Nat _ bH (2 ^ 32) := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hbL
  have hraxe : s.regs.rax.toBitVec = BitVec.ofNat 64 bH := by
    apply BitVec.eq_of_toNat_eq; rw [hrax, BitVec.toNat_ofNat]; lia
  have hzx : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec) = BitVec.ofNat 64 bH := by
    rw [hraxe]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  have hzxn : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat = bH := by
    rw [hzx, BitVec.toNat_ofNat]; lia
  have haz : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 aH))).toNat = aH := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  have hbz : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 bH))).toNat = bH := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  obtain ⟨-, -, -, -, -, hshape, -⟩ := id hregs
  have hk32 : a.a.p.k < 2 ^ 32 := by rw [← hshape.2.1]; exact BitVec.isLt _
  have hpf32 : a.a.M.pfvs.length < 2 ^ 32 := by rw [← htm.npfvs]; exact BitVec.isLt _
  have hd64 : (BitVec.ofNat 64 (dArg a.a)).toNat = dArg a.a := by
    rw [BitVec.toNat_ofNat]; simp only [dArg]; lia
  simp only [CutMem6, frameCellsA]
  xrun hk
  case ht =>
    have hq : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec) = BitVec.ofNat 64 aH := by assumption
    have hab : @Eq Nat aH bH := by
      have := congrArg BitVec.toNat hq
      simp only [hraxe, BitVec.toNat_ofNat, BitVec.toNat_setWidth] at this; lia
    have hdone := ConLecheX86.F2.Prove.F11.PartTpd.R2.done_syn T hab howe
    xcut (.next ⟨g.i + 1, g.σ, g.x, g.φ, g.tm⟩)
    refine And.intro ?_ (henv)
    · exact ⟨hfr, by dsimp only; lia, by dsimp only; lia, hdone⟩
    · have hm' := ConLecheX86.Prove.F11.PartTpd.R2.weaken_cell (a := s.regs.rsp.toBitVec + 64#64) (v := BitVec.ofNat 64 aH) hm (by xent)
      simp only [CutMem, frameCells]
      xsep hm'
    · show 8 * (nmin a.a - (g.i + 1)) + 9 < 8 * (nmin a.a - g.i) + 2
      lia
  case h.h.hf.h.h.h.h =>
    have hq : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec) == BitVec.ofNat 64 aH) = false := by
      assumption
    have hne : aH ≠ bH := by
      intro hab; rw [hzx, hab] at hq; simp at hq
    refine F2.Prove.F7.wpS_callK _ (F := ?F1) (by xtgt) hinf
      (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim, (⟨aH, false, dArg a.a⟩ : HFD)⟩ : KArgs T.V HFD)
      ?hmem ?h14 ?h15 ?hregs ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt]; xent
    case h14 => show s.regs.r14.toBitVec = a.S; rw [h14]; exact hS
    case h15 => show s.regs.r15.toBitVec = a.B; rw [h15]; exact hB
    case hregs => exact ⟨haz, rfl, hd64, haL⟩
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφt
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact hka
    case hxacc => trivial
    case harea => exact hharea
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl ?_)
      refine ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · (have h0 := hm'; repeat (first | with_reducible exact h0 | replace h0 := any_absorb h0))
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      have hrep1' : KRep T.V a.fe x1 σ1 := hrep1
      have hgeo1' : KGeom T.V g.x x1 := hgeo1
      have hext1' : g.σ.store.Ext σ1.store := hext1
      have hext1'_pk := hext1_pk
      have hφ1' : φ1 ≤ g.φ := hφ1
      have hka1 : KAcc T.V a.S a.B x1 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo1'
      have hI1 : @inferTypeCore RState T.I a.a.mode a.fe checkFuel (dArg a.a) aH g.σ = .ok (v1, σ1) := by
        show T.I.infer a.fe (dArg a.a) aH g.σ = _
        rw [T.infer_eq]; exact hm1
      xrun hk
      refine F2.Prove.F7.wpS_callK _ (F := ?F2) (by xtgt) hinf
        (⟨a.S, a.B, a.fe, x1, σ1, φ1, false, a.lo, a.lim, (⟨bH, false, dArg a.a⟩ : HFD)⟩ : KArgs T.V HFD)
        ?hmem ?h14 ?h15 ?hregs ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
      case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt]; xent
      case h14 => show s.regs.r14.toBitVec = a.S; rw [h14]; exact hS
      case h15 => show s.regs.r15.toBitVec = a.B; rw [h15]; exact hB
      case hregs => exact ⟨hzxn, rfl, hd64, hbL.ext hext1'⟩
      case hrep => exact hrep1'
      case hn => exact Nat.le_trans (Nat.le_trans hφ1' hφ) hφt
      case htop => exact Nat.le_trans (Nat.le_trans hφ1' hφ) hφt
      case hlo => exact hlim
      case hneed => show a.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hacc => exact hka1
      case hxacc => trivial
      case harea => exact hharea
      case hal => exact hal0
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl ?_)
        refine ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · (have h0 := hm'; repeat (first | with_reducible exact h0 | replace h0 := any_absorb h0))
      case hret =>
        intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        simp only [ConLecheX86.F2.Prove.F7.KAt]
        have hrep2' : KRep T.V a.fe x2 σ2 := hrep2
        have hgeo2' : KGeom T.V x1 x2 := hgeo2
        have hext2' : σ1.store.Ext σ2.store := hext2
        have hext2'_pk := hext2_pk
        have hφ2' : φ2 ≤ φ1 := hφ2
        have hka2 : KAcc T.V a.S a.B x2 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hka1 hgeo2'
        have hI2 : @inferTypeCore RState T.I a.a.mode a.fe checkFuel (dArg a.a) bH σ1 = .ok (v2, σ2) := by
          show T.I.infer a.fe (dArg a.a) bH σ1 = _
          rw [T.infer_eq]; exact hm2
        xrun hk
        refine F2.Prove.F7.wpS_callK _ (F := ?F3) (by xtgt) hdq
          (⟨a.S, a.B, a.fe, x2, σ2, φ2, false, a.lo, a.lim, (⟨aH, bH, dArg a.a⟩ : HHD)⟩ : KArgs T.V HHD)
          ?hmem ?h14 ?h15 ?hregs ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
        case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt]; xent
        case h14 => show s.regs.r14.toBitVec = a.S; rw [h14]; exact hS
        case h15 => show s.regs.r15.toBitVec = a.B; rw [h15]; exact hB
        case hregs =>
          exact ⟨haz, hzxn, hd64, haL.ext (hext1'.trans hext2'), hbL.ext (hext1'.trans hext2')⟩
        case hrep => exact hrep2'
        case hn => exact Nat.le_trans (Nat.le_trans (Nat.le_trans hφ2' hφ1') hφ) hφt
        case htop => exact Nat.le_trans (Nat.le_trans (Nat.le_trans hφ2' hφ1') hφ) hφt
        case hlo => exact hlim
        case hneed => show a.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
        case hacc => exact hka2
        case hxacc => trivial
        case harea => exact hharea
        case hal => exact hal0
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl ?_)
          refine ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_
          · rw [F7.callEntry_r14]; exact h14
          · rw [F7.callEntry_r15]; exact h15
          · (have h0 := hm'; repeat (first | with_reducible exact h0 | replace h0 := any_absorb h0))
        case hret =>
          intro s3 v3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
          simp only [ConLecheX86.F2.Prove.F7.KAt]
          have hrep3' : KRep T.V a.fe x3 σ3 := hrep3
          have hgeo3' : KGeom T.V x2 x3 := hgeo3
          have hext3' : σ2.store.Ext σ3.store := hext3
          have hext3'_pk := hext3_pk
          have hφ3' : φ3 ≤ φ2 := hφ3
          have hr3 : s3.regs.rax.toBitVec.toNat = v3.toNat := hres3
          have hD3 : @isDefEqCore RState T.I a.a.mode a.fe checkFuel (dArg a.a) aH bH σ2 = .ok (v3, σ3) := by
            show T.I.defeq a.fe (dArg a.a) aH bH σ2 = _
            rw [T.defeq_eq]; exact hm3
          have hG : KGeom T.V g.x x3 := ConLecheX86.F2.Prove.F7.KGeom.trans (ConLecheX86.F2.Prove.F7.KGeom.trans hgeo1' hgeo2') hgeo3'
          have hX3 : g.σ.store.Ext σ3.store := hext1'.trans (hext2'.trans hext3')
          have hX3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1' (hext2'.trans hext3') hext1'_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2' hext3' hext2'_pk hext3'_pk))
          have hΦ3 : φ3 ≤ a.φ := Nat.le_trans (Nat.le_trans (Nat.le_trans hφ3' hφ2') hφ1') hφ
          xrun hk
          case ht =>
            have hq : BitVec.setWidth 32 s3.regs.rax.toBitVec = 0#32 := by assumption
            have h0 : s3.regs.rax.toBitVec.toNat % 2 ^ 32 = 0 := by
              have := congrArg BitVec.toNat hq
              simpa only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] using this
            have hv3 : v3 = false := by
              cases v3 with
              | false => rfl
              | true => rw [Bool.toNat_true] at hr3; lia
            subst hv3
            have hans := ConLecheX86.F2.Prove.F11.PartTpd.R2.ans_defeq T hne hI1 hI2 hD3 howe
            xcut (.exitF ⟨g.i, σ3, x3, φ3, g.tm⟩)
            refine And.intro ?_ (Eq.trans hG.2.2.1 henv)
            · refine ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, htm,
                hrep3', ?_, ?_, hext.trans hX3, hΦ3, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hX3 hext_pk hX3_pk)⟩, hans⟩
              · exact ConLecheX86.F2.Prove.F11.PartTpd.R2.igeom_trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hG)
              · exact ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hG
            · have hm1 := ConLecheX86.Prove.F11.PartTpd.R2.weaken_cell (a := s.regs.rsp.toBitVec + 80#64)
                (v := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)) hm (by xent)
              have hm2 := ConLecheX86.Prove.F11.PartTpd.R2.weaken_cell (a := s.regs.rsp.toBitVec + 64#64) (v := BitVec.ofNat 64 aH) hm1 (by xent)
              simp only [CutMem, frameCells]
              xsep hm2
            · show 2 < 8 * (nmin a.a - g.i) + 2
              lia
          case h.hf =>
            have hq : (BitVec.setWidth 32 s3.regs.rax.toBitVec == 0#32) = false := by assumption
            have hv3 : v3 = true := by
              cases v3 with
              | true => rfl
              | false =>
                rw [Bool.toNat_false] at hr3
                have h00 : s3.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hr3]; rfl)
                rw [h00] at hq; simp at hq
            subst hv3
            have hdone := ConLecheX86.F2.Prove.F11.PartTpd.R2.done_defeq T hne hI1 hI2 hD3 howe
            xcut (.next ⟨g.i + 1, σ3, x3, φ3, g.tm⟩)
            refine And.intro ?_ (Eq.trans hG.2.2.1 henv)
            · refine ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, htm,
                hrep3', ?_, ?_, hext.trans hX3, hΦ3, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hX3 hext_pk hX3_pk)⟩, by dsimp only; lia, by dsimp only; lia, hdone⟩
              · exact ConLecheX86.F2.Prove.F11.PartTpd.R2.igeom_trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hG)
              · exact ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hG
            · have hm1 := ConLecheX86.Prove.F11.PartTpd.R2.weaken_cell (a := s.regs.rsp.toBitVec + 80#64)
                (v := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)) hm (by xent)
              have hm2 := ConLecheX86.Prove.F11.PartTpd.R2.weaken_cell (a := s.regs.rsp.toBitVec + 64#64) (v := BitVec.ofNat 64 aH) hm1 (by xent)
              simp only [CutMem, frameCells]
              xsep hm2
            · show 8 * (nmin a.a - (g.i + 1)) + 9 < 8 * (nmin a.a - g.i) + 2
              lia

end
end ConLecheX86.F2.Prove.F11.PartTpd
