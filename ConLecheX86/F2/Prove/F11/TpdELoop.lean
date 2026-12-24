import ConLecheX86.F2.Prove.F11.TpdEForm
import ConLecheX86.F2.Prove.F11.TpdLoop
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
open ConLecheX86.Prove.F11.Code.IbTargetParamsDefeq (code)
open ConLecheX86.F2.Prove.F11.Dmatch.TcmEC (tpdEC)
open ConLecheX86.Prove.F9 (words32RO_splitB)

variable (T : TierI) [XHost]

theorem r_loopE {k : Nat} (hk : XInfixAt code k) (nd nh nr nc : Nat)
    (hnh : 128 + nh ≤ nd) (hnr : 128 + nr ≤ nd) (hnc : 128 + nc ≤ nd)
    (hna : 128 + TargetAbs.taNeed ≤ nd)
    (hhlb : (hlbInK T nh).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hfr : (fvarRangeK T nr).Meets 0 (Kraken.Labels.label! "ib_fvar_range"))
    (hrc : (replaceCanonK T nc).Meets 0 (Kraken.Labels.label! "ib_replace_fvars"))
    (habs : (ConLecheX86.F2.Prove.F11.TargetAbs.targetAbsK T).Meets 0 (Kraken.Labels.label! "ib_target_abs"))
    (hinf : (inferC T.V T.K fuelTop).Meets 0 (Kraken.Labels.label! "infer"))
    (hdq : (defeqC T.V T.K fuelTop).Meets 0 (Kraken.Labels.label! "defeq"))
    (hbv : ConLecheX86.F2.Prove.F11.Tpd3.BvarBound65536 T.V) (hbw : ConLecheX86.F2.Prove.F11.Tpd3.SatWalkOK T)
    (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cutsE T nd a R ra t).Region ((tpdEC T nd).Outcome 0 a R ra t) (.loop g) := by
  xenter hk
  obtain ⟨hpre, henv⟩ := hpre
  obtain ⟨hfr, hrbp, hi, hdone⟩ := hpre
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
    lia
  xrun hk
  case ht =>
    have hz : s.regs.rbp.toBitVec = s.regs.r13.toBitVec := by assumption
    have hiN : g.i = nmin a.a := by
      have : s.regs.rbp.toBitVec.toNat = s.regs.r13.toBitVec.toNat := by rw [hz]
      lia
    xcut (.exitE g)
    refine And.intro ?_ (henv)
    · exact ⟨hfr, hiN ▸ hdone⟩
    · exact hm
    · lia
  case h.hf =>
    have hz : ¬ (s.regs.rbp.toBitVec = s.regs.r13.toBitVec) := by
      rename_i hne; exact beq_eq_false_iff_ne.1 hne
    have hilt : g.i < nmin a.a := by
      rcases Nat.lt_or_ge g.i (nmin a.a) with h | h
      · exact h
      · exact absurd (by
          apply BitVec.eq_of_toNat_eq
          lia) hz
    have hdsA : g.i < a.a.M.ds.length := by
      have : nmin a.a ≤ a.a.M.ds.length := Nat.min_le_left _ _
      lia
    have hedsB : g.i < a.a.eds.length := by
      have : nmin a.a ≤ a.a.eds.length := Nat.min_le_right _ _
      lia
    have howe : Owe T a.a a.fe a.σ (tpdStepAt T a.a a.fe g.i) g.σ :=
      owe_step T a.a a.fe g.i a.σ g.σ hdsA hedsB hdone
    refine wpS_cutMem_open T a R ra t g _ fun vs ws hok => ?_
    obtain ⟨htmok, hrmA, hvs, hrds, hws, heds⟩ := hok
    have h3 : (3 : Nat) < g.tm.length := by rw [htmok.len]; decide
    simp only [CutMemW]
    rw [← hrbx] at hrmA ⊢
    rw [roWordAt s.regs.rbx.toBitVec g.tm 3 h3]
    xrun hk
    have hlen : vs.length = a.a.M.ds.length := by rw [← hvs, List.length_map]
    have hlt : s.regs.rbp.toBitVec.toNat < vs.length := by lia
    rw [words32RO_splitB _ s.regs.rbp.toBitVec vs hlt]
    xrun hk
    have hePair : (vs.getD s.regs.rbp.toBitVec.toNat 0#32).toNat = pairA a.a g.i := by
      have hlt' : g.i < vs.length := by lia
      simp only [pairA, ← hvs, hrbp, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hlt', Option.map_some, Option.getD_some]
    have hLive : LiveE g.σ.store (pairA a.a g.i) := by
      obtain ⟨-, -, -, -, -, -, -, -, -, hlds, hles⟩ := hregs
      refine (hlds _ ?_).ext hext
      rw [pairA, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdsA]
      exact List.getElem_mem hdsA
    xcallK hhlb with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim,
        ⟨0, 4294967295, pairA a.a g.i⟩⟩ : KArgs T.V HlbArgs) (frame := F1)
    case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt]; xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs => exact ⟨rfl, rfl, by rw [← hePair]; rfl, hLive⟩
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφt
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nh + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact hka
    case hxacc => trivial
    case harea =>
      have := harea.below (n := 128) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 128 = s.regs.rsp.toBitVec - 8#64 by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        lia] at this
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' h14 h15 hkept (Whnf.end_any hm' (by xent))))
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      obtain ⟨hσ1, r, hbrun, hbval⟩ := ConLecheX86.F2.Prove.F11.Tpd3.hlb_bvarB T hbv hbw hrep hLive hm1
      subst hσ1
      xrun hk
      ·
        have hz : (BitVec.setWidth 32 s1.regs.rax.toBitVec == 0#32) = false := by assumption
        have hv := resB_true hres1 hz
        subst hv
        have hne : r ≠ 0 := by
          intro h; rw [h] at hbval; simp at hbval
        xcut (.exitF ⟨g.i, g.σ, x1, φ1, g.tm⟩)
        refine And.intro ?_ (Eq.trans hgeo1.2.2.1 henv)
        · refine ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, rfl, hkept, hS, hB,
            ⟨s0, hs0, hargs, hacc⟩, hal, htm, hrep1, ?_, ?_, hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)⟩,
            ans_A1 T a.a a.fe g.i a.σ g.σ g.σ r hbrun hne howe⟩
          · exact ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1)
          · exact hka.of_geom hgeo1
        · refine SepProp.Satisfies.mono
            (cutMem_close T a R ra t ⟨g.i, g.σ, x1, φ1, g.tm⟩ _ vs ws
              ⟨htmok, hrbx ▸ hrmA, hvs, hrds, hws, heds⟩) ?_
          refine SepProp.Satisfies.mono ?_ hm
          simp only [ConLecheX86.F2.Prove.F7.KAt, CutMemW]
          rw [← hrbx, roWordAt s.regs.rbx.toBitVec g.tm 3 h3,
            words32RO_splitB _ s.regs.rbp.toBitVec vs hlt]
          simp only [show (8 * 3 : Nat) = 24 from rfl, show (3 + 1 : Nat) = 4 from rfl]
          rw [show s.regs.rbx.toBitVec + 24#64 + 8#64 = s.regs.rbx.toBitVec + 32#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
          xent
        · lia
      ·
        have hv := resB_false hres1 (by assumption)
        subst hv
        have h0 : r = 0 := by
          have : (r != 0) = false := hbval
          simpa using this
        rw [h0] at hbrun
        xcut (.mid ⟨g.i, g.σ, x1, φ1, g.tm⟩ 0 (restA1 T a.a a.fe g.i))
        refine And.intro ?_ (Eq.trans hgeo1.2.2.1 henv)
        · refine ⟨⟨⟨htsp, hrbx, hr12, hr13, h14, h15, rfl, hkept, hS, hB,
            ⟨s0, hs0, hargs, hacc⟩, hal, htm, hrep1, ?_, ?_, hext.trans hext1,
            Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)⟩, hrbp, hilt,
            owe_A1 T a.a a.fe g.i a.σ g.σ g.σ hbrun howe⟩, rfl⟩
          · exact ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1)
          · exact hka.of_geom hgeo1
        · refine SepProp.Satisfies.mono
            (cutMem_close T a R ra t ⟨g.i, g.σ, x1, φ1, g.tm⟩ _ vs ws
              ⟨htmok, hrbx ▸ hrmA, hvs, hrds, hws, heds⟩) ?_
          refine SepProp.Satisfies.mono ?_ hm
          simp only [ConLecheX86.F2.Prove.F7.KAt, CutMemW]
          rw [← hrbx, roWordAt s.regs.rbx.toBitVec g.tm 3 h3,
            words32RO_splitB _ s.regs.rbp.toBitVec vs hlt]
          simp only [show (8 * 3 : Nat) = 24 from rfl, show (3 + 1 : Nat) = 4 from rfl]
          rw [show s.regs.rbx.toBitVec + 24#64 + 8#64 = s.regs.rbx.toBitVec + 32#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
          xent
        · lia

end
end ConLecheX86.F2.Prove.F11.PartTpd
