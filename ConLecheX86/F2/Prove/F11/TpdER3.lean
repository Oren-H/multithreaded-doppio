import ConLecheX86.F2.Prove.F11.TpdEForm
import ConLecheX86.F2.Prove.F11.TpdR3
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
import ConLecheX86.F2.Prove.F11.Tpd3Hlb
import ConLecheX86.F2.Prove.F11.TpdForm
import ConLecheX86.F2.Prove.F11.TpdLoop
import ConLecheX86.F2.Prove.F11.TpdModel
import ConLecheX86.F2.Prove.F11.TpdOwe
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.WhnfModel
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
open ConLecheX86.Prove.F11.Code.IbTargetParamsDefeq (code code_eq_text)
open ConLecheX86.F2.Prove.F11.Dmatch.TcmEC (tpdEC)
open ConLecheX86.Prove.F9 (words32RO_splitB)

variable (T : TierI) [XHost]

set_option linter.unusedVariables false in
set_option maxHeartbeats 1600000 in
/-- `r_c1E` over the link (`hnd` unused, in the statement for the composition's uniform form). -/
theorem r_c1_linkE {k : Nat} (hk : XInfixAt code k) (nd nh : Nat) (hnd : 120 ≤ nd) (hnh : 128 + nh ≤ nd)
    (hhlb : (hlbInK T nh).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hlink : HlbLink T)
    (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cutsE T nd a R ra t).Region ((tpdEC T nd).Outcome 0 a R ra t) (.mid g 0 (restA1 T a.a a.fe g.i)) := by
  xenter hk
  obtain ⟨hpre, henv⟩ := hpre
  obtain ⟨⟨hfr, hrbp, hilt, howe⟩, -⟩ := hpre
  obtain ⟨htsp, hrbx, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, htm,
    hrep, hgeo, hka, hext, hφ, hext_pk⟩ := id hfr
  obtain ⟨-, -, hregs, -, hφt, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka0, hra, hxacc, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs120 : s.regs.rsp.toBitVec.toNat + 120 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 120) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    omega
  have hts : t.regs.rsp.toBitVec - 120#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 120) (by omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 120 = s.regs.rsp.toBitVec from hts] at hsr hsw
  have hdsA : g.i < a.a.M.ds.length := by
    have : nmin a.a ≤ a.a.M.ds.length := Nat.min_le_left _ _
    omega
  have hedsB : g.i < a.a.eds.length := by
    have : nmin a.a ≤ a.a.eds.length := Nat.min_le_right _ _
    omega
  refine wpS_cutMem_open T a R ra t g _ fun vs ws hok => ?_
  obtain ⟨htmok, hrmA, hvs, hrds, hws, heds⟩ := id hok
  simp only [CutMemW, frameCells]
  xrun hk
  have hlen : ws.length = a.a.eds.length := by rw [← hws, List.length_map]
  have hlt : s.regs.rbp.toBitVec.toNat < ws.length := by omega
  rw [words32RO_splitB _ s.regs.rbp.toBitVec ws hlt]
  xrun hk
  have hePair : (ws.getD s.regs.rbp.toBitVec.toNat 0#32).toNat = pairB a.a g.i := by
    have hlt' : g.i < ws.length := by omega
    simp only [pairB, ← hws, hrbp, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hlt', Option.map_some, Option.getD_some]
  have hLive : LiveE g.σ.store (pairB a.a g.i) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hles⟩ := hregs
    refine (hles _ ?_).ext hext
    rw [pairB, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hedsB]
    exact List.getElem_mem hedsB
  xcallK hhlb with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim,
      ⟨0, 4294967295, pairB a.a g.i⟩⟩ : KArgs T.V HlbArgs) (frame := F1)
  case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt]; xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs => exact ⟨rfl, rfl, by rw [← hePair]; rfl, hLive⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφt
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nh + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hka
  case hxacc => trivial
  case harea =>
    have := harea.below (n := 128) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 128 = s.regs.rsp.toBitVec - 8#64 by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega] at this
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept (end_any3 hm' (by xent))))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    have hm1' : hasLooseBVarInH 0 4294967295 (pairB a.a g.i) g.σ = .ok (v1, σ1) := hm1
    have hrax : s1.regs.rax.toBitVec.toNat = v1.toNat := hres1
    obtain ⟨rfl, r, hb, hrv⟩ := hlink hrep hLive hm1'
    have hfr1 : IGeom T a.x x1 := igeom_trans3 T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1)
    xrun hk
    case ht =>
      rename_i hne
      have hv1 : v1 = true := by
        cases v1
        · exfalso
          have h0 : BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_setWidth, hrax]; rfl
          rw [h0] at hne
          exact absurd hne (by decide)
        · rfl
      subst hv1
      have hr : r ≠ 0 := by simpa using hrv
      xcut (.exitF ⟨g.i, g.σ, x1, φ1, g.tm⟩)
      refine And.intro ?_ (Eq.trans hgeo1.2.2.1 henv)
      · exact ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB,
          ⟨s0, hs0, hargs, hacc⟩, hal, htm, hrep1, hfr1, hka.of_geom hgeo1, hext.trans hext1,
          Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)⟩, ans_A2 T a.a a.fe g.i a.σ g.σ g.σ r hb hr howe⟩
      · refine SepProp.Satisfies.mono (cutMem_close T a R ra t _ _ vs ws hok) ?_
        simp only [CutMemW, frameCells]
        rw [words32RO_splitB _ s.regs.rbp.toBitVec ws hlt]
        xsep hm
      · simp only [Fin.val_zero]; omega
    case h.hf =>
      rename_i heq
      have hv1 : v1 = false := by
        cases v1
        · rfl
        · exfalso
          have h1 : (BitVec.setWidth 32 s1.regs.rax.toBitVec).toNat = 1 := by
            rw [BitVec.toNat_setWidth, hrax]; rfl
          rw [heq] at h1
          exact absurd h1 (by decide)
      subst hv1
      have hr : r = 0 := by simpa using hrv
      subst hr
      xcut (.mid ⟨g.i, g.σ, x1, φ1, g.tm⟩ 1 (restA2 T a.a a.fe g.i))
      refine And.intro ?_ (Eq.trans hgeo1.2.2.1 henv)
      · exact ⟨⟨⟨htsp, hrbx, hr12, hr13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB,
          ⟨s0, hs0, hargs, hacc⟩, hal, htm, hrep1, hfr1, hka.of_geom hgeo1, hext.trans hext1,
          Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)⟩, hrbp, hilt, owe_A2 T a.a a.fe g.i a.σ g.σ g.σ hb howe⟩, rfl⟩
      · refine SepProp.Satisfies.mono (cutMem_close T a R ra t _ _ vs ws hok) ?_
        simp only [CutMemW, frameCells]
        rw [words32RO_splitB _ s.regs.rbp.toBitVec ws hlt]
        xsep hm
      · simp only [Fin.val_zero, Fin.val_one]; omega

theorem r_c1_viewE {k : Nat} (hk : XInfixAt code k) (nd nh : Nat) (hnd : 120 ≤ nd) (hnh : 128 + nh ≤ nd)
    (hhlb : (hlbInK T nh).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hbv : ConLecheX86.F2.Prove.F11.Tpd3.BvarBound65536 T.V) (hbw : ConLecheX86.F2.Prove.F11.Tpd3.SatWalkOK T)
    (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cutsE T nd a R ra t).Region ((tpdEC T nd).Outcome 0 a R ra t) (.mid g 0 (restA1 T a.a a.fe g.i)) :=
  r_c1_linkE T hk nd nh hnd hnh hhlb (hlbLink_of_view T hbv hbw) a R ra t g

set_option linter.unusedVariables false in
set_option maxHeartbeats 1600000 in
/-- **`r_c2E`**.  `hnd` is not used by the proof; it is in the statement so that every region of the pair has the
form the composition asks for. -/
theorem r_c2E {k : Nat} (hk : XInfixAt code k) (nd nr : Nat) (hnd : 120 ≤ nd) (hnr : 128 + nr ≤ nd)
    (hfr : (fvarRangeK T nr).Meets 0 (Kraken.Labels.label! "ib_fvar_range"))
    (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cutsE T nd a R ra t).Region ((tpdEC T nd).Outcome 0 a R ra t) (.mid g 1 (restA2 T a.a a.fe g.i)) := by
  xenter hk
  obtain ⟨hpre, henv⟩ := hpre
  obtain ⟨⟨hfm, hrbp, hilt, howe⟩, -⟩ := hpre
  obtain ⟨htsp, hrbx, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, htm,
    hrep, hgeo, hka, hext, hφ, hext_pk⟩ := id hfm
  obtain ⟨-, -, hregs, -, hφt, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka0, hra, hxacc, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs120 : s.regs.rsp.toBitVec.toNat + 120 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 120) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    omega
  have hts : t.regs.rsp.toBitVec - 120#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 120) (by omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 120 = s.regs.rsp.toBitVec from hts] at hsr hsw
  have hdsA : g.i < a.a.M.ds.length := by
    have : nmin a.a ≤ a.a.M.ds.length := Nat.min_le_left _ _
    omega
  refine wpS_cutMem_open T a R ra t g _ fun vs ws hok => ?_
  obtain ⟨htmok, hrmA, hvs, hrds, hws, heds⟩ := id hok
  have h3 : (3 : Nat) < g.tm.length := by rw [htmok.len]; decide
  simp only [CutMemW, frameCells]
  rw [← hrbx] at hrmA ⊢
  rw [roWordAt s.regs.rbx.toBitVec g.tm 3 h3]
  xrun hk
  have hlen : vs.length = a.a.M.ds.length := by rw [← hvs, List.length_map]
  have hlt : s.regs.rbp.toBitVec.toNat < vs.length := by omega
  rw [words32RO_splitB _ s.regs.rbp.toBitVec vs hlt]
  xrun hk
  have hePair : (vs.getD s.regs.rbp.toBitVec.toNat 0#32).toNat = pairA a.a g.i := by
    have hlt' : g.i < vs.length := by omega
    simp only [pairA, ← hvs, hrbp, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hlt', Option.map_some, Option.getD_some]
  have hLive : LiveE g.σ.store (pairA a.a g.i) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hlds, -⟩ := hregs
    refine (hlds _ ?_).ext hext
    rw [pairA, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdsA]
    exact List.getElem_mem hdsA
  xcallK hfr with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim, ⟨pairA a.a g.i⟩⟩ : KArgs T.V E1)
    (frame := F1)
  case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt]; xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs => exact ⟨by rw [← hePair]; rfl, hLive⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφt
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nr + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hka
  case hxacc => trivial
  case harea =>
    have := harea.below (n := 128) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 128 = s.regs.rsp.toBitVec - 8#64 by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega] at this
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept (end_any3 hm' (by xent))))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    have hm1' : @fvarB RState T.I coreWalkFuel (pairA a.a g.i) g.σ = .ok (v1, σ1) := hm1
    have hrax : s1.regs.rax.toBitVec.toNat = v1 := hres1
    have hfr1 : IGeom T a.x x1 := igeom_trans3 T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1)
    simp only [mapWords, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
    have hp32 : a.a.M.pfvs.length < 2 ^ 32 := by
      rw [← htmok.npfvs]; exact BitVec.isLt _
    have hpn : (BitVec.ofNat 64 a.a.M.pfvs.length).toNat = a.a.M.pfvs.length := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hok' : ListsOK T a ⟨g.i, σ1, x1, φ1, g.tm⟩ vs ws := hok
    xrun hk
    case ht =>
      rename_i hgt
      have hnle : ¬ v1 ≤ a.a.M.pfvs.length := by
        have hgt' : (BitVec.ofNat 64 a.a.M.pfvs.length).toNat < s1.regs.rax.toBitVec.toNat := by
          simpa [BitVec.ult] using hgt
        rw [hpn, hrax] at hgt'
        exact Nat.not_le.mpr hgt'
      xcut (.exitF ⟨g.i, σ1, x1, φ1, g.tm⟩)
      refine And.intro ?_ (Eq.trans hgeo1.2.2.1 henv)
      · exact ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB,
          ⟨s0, hs0, hargs, hacc⟩, hal, htm, hrep1, hfr1, hka.of_geom hgeo1, hext.trans hext1,
          Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)⟩, ans_A3 T a.a a.fe g.i a.σ g.σ σ1 v1 hm1' hnle howe⟩
      · refine SepProp.Satisfies.mono (cutMem_close T a R ra t _ _ vs ws hok') ?_
        simp only [CutMemW, frameCells, mapWords, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
        rw [← hrbx, roWordAt s.regs.rbx.toBitVec g.tm 3 h3, words32RO_splitB _ s.regs.rbp.toBitVec vs hlt]
        xnormt
        xsep hm
      · simp only [Fin.val_one]; omega
    case h.hf =>
      rename_i hng
      have hle : v1 ≤ a.a.M.pfvs.length := by
        have hng' : ¬ (BitVec.ofNat 64 a.a.M.pfvs.length).toNat < s1.regs.rax.toBitVec.toNat := by
          simpa [BitVec.ult] using hng
        rw [hpn, hrax] at hng'
        exact Nat.not_lt.mp hng'
      xcut (.mid ⟨g.i, σ1, x1, φ1, g.tm⟩ 2 (restA3 T a.a a.fe g.i))
      refine And.intro ?_ (Eq.trans hgeo1.2.2.1 henv)
      · exact ⟨⟨⟨htsp, hrbx, hr12, hr13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB,
          ⟨s0, hs0, hargs, hacc⟩, hal, htm, hrep1, hfr1, hka.of_geom hgeo1, hext.trans hext1,
          Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)⟩, hrbp, hilt, owe_A3 T a.a a.fe g.i a.σ g.σ σ1 v1 hm1' hle howe⟩, rfl⟩
      · refine SepProp.Satisfies.mono (cutMem_close T a R ra t _ _ vs ws hok') ?_
        simp only [CutMemW, frameCells, mapWords, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
        rw [← hrbx, roWordAt s.regs.rbx.toBitVec g.tm 3 h3, words32RO_splitB _ s.regs.rbp.toBitVec vs hlt]
        xnormt
        xsep hm
      · simp only [Fin.val_one, Fin.val_two]; omega

set_option linter.unusedVariables false in
set_option maxHeartbeats 1600000 in
/-- **`r_c3E`**.  `hnd` is not used by the proof; it is in the statement for the composition's uniform form. -/
theorem r_c3E {k : Nat} (hk : XInfixAt code k) (nd nr : Nat) (hnd : 120 ≤ nd) (hnr : 128 + nr ≤ nd)
    (hfr : (fvarRangeK T nr).Meets 0 (Kraken.Labels.label! "ib_fvar_range"))
    (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cutsE T nd a R ra t).Region ((tpdEC T nd).Outcome 0 a R ra t) (.mid g 2 (restA3 T a.a a.fe g.i)) := by
  xenter hk
  obtain ⟨hpre, henv⟩ := hpre
  obtain ⟨⟨hfm, hrbp, hilt, howe⟩, -⟩ := hpre
  obtain ⟨htsp, hrbx, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, htm,
    hrep, hgeo, hka, hext, hφ, hext_pk⟩ := id hfm
  obtain ⟨-, -, hregs, -, hφt, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka0, hra, hxacc, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs120 : s.regs.rsp.toBitVec.toNat + 120 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 120) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    omega
  have hts : t.regs.rsp.toBitVec - 120#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 120) (by omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 120 = s.regs.rsp.toBitVec from hts] at hsr hsw
  have hedsB : g.i < a.a.eds.length := by
    have : nmin a.a ≤ a.a.eds.length := Nat.min_le_right _ _
    omega
  refine wpS_cutMem_open T a R ra t g _ fun vs ws hok => ?_
  obtain ⟨htmok, hrmA, hvs, hrds, hws, heds⟩ := id hok
  simp only [CutMemW, frameCells]
  xrun hk
  have hlen : ws.length = a.a.eds.length := by rw [← hws, List.length_map]
  have hlt : s.regs.rbp.toBitVec.toNat < ws.length := by omega
  rw [words32RO_splitB _ s.regs.rbp.toBitVec ws hlt]
  xrun hk
  have hePair : (ws.getD s.regs.rbp.toBitVec.toNat 0#32).toNat = pairB a.a g.i := by
    have hlt' : g.i < ws.length := by omega
    simp only [pairB, ← hws, hrbp, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hlt', Option.map_some, Option.getD_some]
  have hLive : LiveE g.σ.store (pairB a.a g.i) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hles⟩ := hregs
    refine (hles _ ?_).ext hext
    rw [pairB, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hedsB]
    exact List.getElem_mem hedsB
  xcallK hfr with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim, ⟨pairB a.a g.i⟩⟩ : KArgs T.V E1)
    (frame := F1)
  case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt]; xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs => exact ⟨by rw [← hePair]; rfl, hLive⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφt
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nr + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hka
  case hxacc => trivial
  case harea =>
    have := harea.below (n := 128) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 128 = s.regs.rsp.toBitVec - 8#64 by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega] at this
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept (end_any3 hm' (by xent))))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    have hm1' : @fvarB RState T.I coreWalkFuel (pairB a.a g.i) g.σ = .ok (v1, σ1) := hm1
    have hrax : s1.regs.rax.toBitVec.toNat = v1 := hres1
    have hfr1 : IGeom T a.x x1 := igeom_trans3 T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1)
    simp only [mapWords, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
    have hp32 : a.a.M.pfvs.length < 2 ^ 32 := by
      rw [← htmok.npfvs]; exact BitVec.isLt _
    have hpn : (BitVec.ofNat 64 a.a.M.pfvs.length).toNat = a.a.M.pfvs.length := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hok' : ListsOK T a ⟨g.i, σ1, x1, φ1, g.tm⟩ vs ws := hok
    xrun hk
    case ht =>
      rename_i hgt
      have hnle : ¬ v1 ≤ a.a.M.pfvs.length := by
        have hgt' : (BitVec.ofNat 64 a.a.M.pfvs.length).toNat < s1.regs.rax.toBitVec.toNat := by
          simpa [BitVec.ult] using hgt
        rw [hpn, hrax] at hgt'
        exact Nat.not_le.mpr hgt'
      xcut (.exitF ⟨g.i, σ1, x1, φ1, g.tm⟩)
      refine And.intro ?_ (Eq.trans hgeo1.2.2.1 henv)
      · exact ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB,
          ⟨s0, hs0, hargs, hacc⟩, hal, htm, hrep1, hfr1, hka.of_geom hgeo1, hext.trans hext1,
          Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)⟩, ans_A4 T a.a a.fe g.i a.σ g.σ σ1 v1 hm1' hnle howe⟩
      · refine SepProp.Satisfies.mono (cutMem_close T a R ra t _ _ vs ws hok') ?_
        simp only [CutMemW, frameCells, mapWords, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
        rw [words32RO_splitB _ s.regs.rbp.toBitVec ws hlt]
        xnormt
        xsep hm
      · simp only [Fin.val_two]; omega
    case h.hf =>
      rename_i hng
      have hle : v1 ≤ a.a.M.pfvs.length := by
        have hng' : ¬ (BitVec.ofNat 64 a.a.M.pfvs.length).toNat < s1.regs.rax.toBitVec.toNat := by
          simpa [BitVec.ult] using hng
        rw [hpn, hrax] at hng'
        exact Nat.not_lt.mp hng'
      xcut (.cut4 ⟨g.i, σ1, x1, φ1, g.tm⟩)
      refine And.intro ?_ (Eq.trans hgeo1.2.2.1 henv)
      · exact ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB,
          ⟨s0, hs0, hargs, hacc⟩, hal, htm, hrep1, hfr1, hka.of_geom hgeo1, hext.trans hext1,
          Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)⟩, hrbp, hilt, owe_A4 T a.a a.fe g.i a.σ g.σ σ1 v1 hm1' hle howe⟩
      · refine SepProp.Satisfies.mono (cutMem_close T a R ra t _ _ vs ws hok') ?_
        simp only [CutMemW, frameCells, mapWords, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
        rw [words32RO_splitB _ s.regs.rbp.toBitVec ws hlt]
        xnormt
        xsep hm
      · simp only [Fin.val_two]; omega

end
end ConLecheX86.F2.Prove.F11.PartTpd
