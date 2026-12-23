import ConLecheX86.F2.Prove.F11.CrestKeepCanonCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.CrestCanonCuts
import ConLecheX86.F2.Prove.F11.CrestCode
import ConLecheX86.F2.Prove.F11.CrestForms
import ConLecheX86.F2.Prove.F11.CrestIpwOwn
import ConLecheX86.F2.Prove.F11.CrestIpwOwnKeep
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.InstPisWith
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.InstPisWithModel
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.ReplaceK
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.CrestCanonCuts
import ConLecheX86.Prove.F11.CrestCanonInst
import ConLecheX86.Prove.F11.CrestCanonFin
import ConLecheX86.Prove.F11.CrestIpwOwn
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Crest.Canon
open_if_ns ConLecheX86.Prove.F11.Crest.Canon
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Crest

open ConLecheX86.Prove.F11.Nest
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest ConLecheX86.F2.Prove.F11.Crest

variable [XHost] (T : TierI)

set_option maxHeartbeats 4000000 in
theorem r_loopK {k : Nat} (hk : XInfixAt CrestCode.code k) (nd : Nat) (hnd : 72 ≤ nd) {ndm : Nat}
    (hsl : ndm + 8 ≤ cStackSlack)
    (hlz : (mkLZeroK T.V ndm).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hso : (mkSortK T.V ndm).Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (hfv : (ConLecheX86.F2.Prove.F7.mkFVarK T.V ndm).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (a : IArgs T CCA) (R : SepProp) (ra : Int64) (t : MachineData) (g : LG T) :
    (cutsK T nd a R ra t).Region ((nccKC T nd).Outcome 0 a R ra t) (.loop g) := by
  xenter hk
  obtain ⟨henv, hfr, hr12, hlg⟩ := hpre
  obtain ⟨f13, fsp, flim, flimsp, fφt, farea, fwb, fw13, fal⟩ := fr_facts T hnd hfr
  obtain ⟨hil, hbl, htk, hmap, hlive, hrep, hgeo, hka, hext, hφ, hext_pk⟩ := hlg
  have hfr0 := hfr
  obtain ⟨htsp, hrbx, hrsp, hrbp, hn32, hlimB, h14, h15, hdf, hkept, hS, hB, hex, hal⟩ := hfr0
  have hsl' : cStackSlack = 1048576 := rfl
  xrun hk
  case ht =>
    have hge : s.regs.r12.toBitVec.ult s.regs.rbp.toBitVec = false := by assumption
    have hiN : g.i = a.a.n := by simp only [BitVec.ult, decide_eq_false_iff_not] at hge; omega
    have htk' : g.bw = g.phs.map (BitVec.ofNat 32) := by
      rw [← htk, hiN, ← hbl, List.take_length]
    xcut (.inst g)
    · refine ⟨henv, hfr, htk', ?_, ?_, hlive, hrep, hgeo, hka, hext, hφ, hext_pk⟩
      · have := congrArg List.length htk'; rw [List.length_map] at this; omega
      · rw [nestPhs_eq, ← hiN]; exact hmap
    · exact hm
    · show 1 < a.a.n - g.i + 2
      omega
  case hf =>
    have hlt' : s.regs.r12.toBitVec.ult s.regs.rbp.toBitVec = true := by assumption
    have hiL : g.i < a.a.n := by simp only [BitVec.ult, decide_eq_true_eq] at hlt'; omega
    refine F7.wpS_callK T.V (F := ?F) (by xtgt) hlz
      (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim, ()⟩ : F7.KArgs T.V Unit)
      ?hmem ?h14 ?h15 ?hregs ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case hmem =>
      simp only [F7.KAt]
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs => trivial
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ fφt
    case htop => exact Nat.le_trans hφ fφt
    case hlo => exact flim
    case hneed => show a.lo.toNat + ndm + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hacc => exact hka
    case hxacc => trivial
    case harea => exact farea
    case hal => exact fal
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · exact Satisfies.mono (by jxaf) hm'
    case hret =>
      intro s1 z σ1 x1 φ1 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      obtain ⟨hrax1, hdz⟩ := hres1
      have hz32 : z < 2 ^ 32 := decodeL_lt32 hrep1.1.wf hdz
      have hrax1' : s1.regs.rax.toBitVec.toNat = z := hrax1
      simp only [F7.KAt, emp_sepConj]
      xrun hk
      refine F7.wpS_callK T.V (F := ?F2) (by xtgt) hso
        (⟨a.S, a.B, a.fe, x1, σ1, φ1, false, a.lo, a.lim, ⟨z⟩⟩ : F7.KArgs T.V SA)
        ?hmem2 ?h142 ?h152 ?hregs2 ?hrep2 ?hn2 ?htop2 ?hlo2 ?hneed2 ?hacc2 ?hxacc2 ?harea2 ?hal2 ?hdf2 ?hret2 ?hend2
      case hmem2 =>
        simp only [F7.KAt]
        xent
      case h142 => show s.regs.r14.toBitVec = a.S; rw [h14]; exact hS
      case h152 => show s.regs.r15.toBitVec = a.B; rw [h15]; exact hB
      case hregs2 =>
        refine ⟨?_, hdz⟩
        show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = z
        simp only [BitVec.toNat_setWidth]
        rw [hrax1', Nat.mod_eq_of_lt hz32, Nat.mod_eq_of_lt (Nat.lt_trans hz32 (by decide))]
      case hrep2 => exact hrep1
      case hn2 => exact Nat.le_trans hφ1 (Nat.le_trans hφ fφt)
      case htop2 => exact Nat.le_trans hφ1 (Nat.le_trans hφ fφt)
      case hlo2 => exact flim
      case hneed2 => show a.lo.toNat + ndm + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
      case hacc2 => exact ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo1
      case hxacc2 => trivial
      case harea2 => exact farea
      case hal2 => exact fal
      case hdf2 => rfl
      case hend2 =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · exact Satisfies.mono (by jxaf) hm'
      case hret2 =>
        intro s2 sh σ2 x2 φ2 hM2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        obtain ⟨hrax2, hlsh⟩ := hres2
        have hrax2' : s2.regs.rax.toBitVec.toNat = sh := hrax2
        have hsh32 : sh < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep2.1.wf2 hlsh
        simp only [F7.KAt, emp_sepConj]
        xrun hk
        refine F7.wpS_callK T.V (F := ?F3) (by xtgt) hfv
          (⟨a.S, a.B, a.fe, x2, σ2, φ2, false, a.lo, a.lim, ⟨g.i, sh⟩⟩ : F7.KArgs T.V NH)
          ?hmem3 ?h143 ?h153 ?hregs3 ?hrep3 ?hn3 ?htop3 ?hlo3 ?hneed3 ?hacc3 ?hxacc3 ?harea3 ?hal3 ?hdf3 ?hret3
          ?hend3
        case hmem3 =>
          simp only [F7.KAt]
          xent
        case h143 => show s.regs.r14.toBitVec = a.S; rw [h14]; exact hS
        case h153 => show s.regs.r15.toBitVec = a.B; rw [h15]; exact hB
        case hregs3 =>
          refine ⟨hr12, ?_, hlsh⟩
          show (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = sh
          simp only [BitVec.toNat_setWidth]
          rw [hrax2', Nat.mod_eq_of_lt hsh32, Nat.mod_eq_of_lt (Nat.lt_trans hsh32 (by decide))]
        case hrep3 => exact hrep2
        case hn3 => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 (Nat.le_trans hφ fφt))
        case htop3 => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 (Nat.le_trans hφ fφt))
        case hlo3 => exact flim
        case hneed3 => show a.lo.toNat + ndm + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
        case hacc3 => exact ConLecheX86.F2.Prove.F7.KAcc.of_geom (ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo1) hgeo2
        case hxacc3 => trivial
        case harea3 => exact farea
        case hal3 => exact fal
        case hdf3 => rfl
        case hend3 =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
          · rw [F7.callEntry_r14]; exact h14
          · rw [F7.callEntry_r15]; exact h15
          · exact Satisfies.mono (by jxaf) hm'
        case hret3 =>
          intro s3 h σ3 x3 φ3 hM3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
          obtain ⟨hrax3, hlh⟩ := hres3
          have hrax3' : s3.regs.rax.toBitVec.toNat = h := hrax3
          have hh32 : h < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep3.1.wf2 hlh
          have hwr : WrOK s.regs.rbx.toBitVec (4 * g.bw.length) :=
            fwb.within (by rw [BitVec.sub_self, BitVec.toNat_zero, hbl]; exact Nat.zero_add _ ▸ bufSz_ge _)
          have hl : s.regs.r12.toBitVec.toNat < g.bw.length := by rw [hr12, hbl]; exact hiL
          simp only [F7.KAt, emp_sepConj, FrameM]
          xrun hk
          have hv : BitVec.setWidth 32 s3.regs.rax.toBitVec = BitVec.ofNat 32 h := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_setWidth, hrax3', BitVec.toNat_ofNat]
          rw [hv, hr12]
          xcut (.loop ⟨g.i + 1, g.phs ++ [h], g.bw.set g.i (BitVec.ofNat 32 h), σ3, x3, φ3⟩)
          ·
            refine ⟨hgeo3.2.2.1.trans (hgeo2.2.2.1.trans (hgeo1.2.2.1.trans henv)),
              ⟨htsp, hrbx, hrsp, hrbp, hn32, hlimB, h14, h15, rfl, hkept, hS, hB, hex, hal⟩, ?_,
              show g.i + 1 ≤ a.a.n by omega, by rw [List.length_set]; exact hbl, ?_,
              phs_succ T hmap (phs_step T hM1 hM2 hM3), ?_, hrep3,
              ConLecheX86.F2.Prove.F11.InstPis.igeom_trans T hgeo (ConLecheX86.F2.Prove.F11.InstPis.igeom_trans T (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1)
                (ConLecheX86.F2.Prove.F11.InstPis.igeom_trans T (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo2) (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo3))),
              ConLecheX86.F2.Prove.F7.KAcc.of_geom (ConLecheX86.F2.Prove.F7.KAcc.of_geom (ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo1) hgeo2) hgeo3,
              ConLecheX86.Model.Store.Ext.trans hext (ConLecheX86.Model.Store.Ext.trans hext1 (ConLecheX86.Model.Store.Ext.trans hext2 hext3)),
              Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ)), (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext (ConLecheX86.Model.Store.Ext.trans hext1 (ConLecheX86.Model.Store.Ext.trans hext2 hext3)) hext_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 (ConLecheX86.Model.Store.Ext.trans hext2 hext3) hext1_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 hext3 hext2_pk hext3_pk)))⟩
            · show (s.regs.r12.toBitVec + 1#64).toNat = g.i + 1
              rw [BitVec.toNat_add, hr12]
              simp only [BitVec.toNat_ofNat]
              omega
            · rw [take_set_succ (by rw [hbl]; exact hiL), htk, List.map_append]
              rfl
            · intro h' hh'
              rcases List.mem_append.1 hh' with hh | hh
              · exact (((hlive h' hh).ext hext1).ext hext2).ext hext3
              · rw [List.mem_singleton.1 hh]; exact hlh
          · simp only [FrameM]
            xsep hm
          · show a.a.n - (g.i + 1) + 2 < a.a.n - g.i + 2
            omega

end ConLecheX86.F2.Prove.F11.Crest.Canon
