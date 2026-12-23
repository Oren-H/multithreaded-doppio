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
theorem r_instK {k : Nat} (hk : XInfixAt CrestCode.code k) (nd : Nat) (hnd : 72 ≤ nd) {ndi nda : Nat}
    (hsli : ndi + 56 ≤ cStackSlack) (hsla : nda + 8 ≤ cStackSlack)
    (hip : (ipwOKC T ndi).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with"))
    (hra : (ConLecheX86.F2.Prove.F11.ReplaceK.replaceAppsK T nda).Meets 0 (Kraken.Labels.label! "ib_replace_apps"))
    (a : IArgs T CCA) (R : SepProp) (ra : Int64) (t : MachineData) (g : LG T) :
    (cutsK T nd a R ra t).Region ((nccKC T nd).Outcome 0 a R ra t) (.inst g) := by
  xenter hk
  obtain ⟨henv, hfr, hig⟩ := hpre
  obtain ⟨f13, fsp, flim, flimsp, fφt, farea, fwb, fw13, fal⟩ := fr_facts T hnd hfr
  obtain ⟨hbw, hpl, hnp, hlive, hrep, hgeo, hka, hext, hφ, hext_pk⟩ := hig
  have hfr0 := hfr
  obtain ⟨htsp, hrbx, hrsp, hrbp, hn32, hlimB, h14, h15, hdf, hkept, hS, hB, hex, hal⟩ := hfr0
  obtain ⟨s0, hs0, hargs, hacc⟩ := id hex
  obtain ⟨-, -, ⟨⟨hdi, hsi, hdx, hus, hls, hcx, hr8, hcty⟩, hnl⟩, -, -, -, -, hroom⟩ := id hargs
  obtain ⟨-, hracc, -, -⟩ := id hacc
  have hsl' : cStackSlack = 1048576 := rfl
  have hcty' : LiveE g.σ.store a.a.cty := hcty.ext hext
  have hcty32 : a.a.cty < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hcty'
  have hrd : RdOK s.regs.rbx.toBitVec (4 * g.phs.length) :=
    RdOK.of_wr (fwb.within (by rw [BitVec.sub_self, BitVec.toNat_zero, hpl]; exact Nat.zero_add _ ▸ bufSz_ge _))
  simp only [FrameM]
  rw [hbw]
  xrun hk
  refine wpS_callIE T (F := ?F) (by xtgt) hip
    (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, a.rt, a.rl, ⟨s.regs.rbx.toBitVec, g.phs, a.a.cty⟩⟩ :
      IArgs T InstPis.IPA)
    ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret
    ?hend
  case hmem =>
    simp only [IAt, ipSigO]
    xent
  case h14 => show s.regs.r14.toBitVec = a.S; rw [h14]; exact hS
  case h15 => show s.regs.r15.toBitVec = a.B; rw [h15]; exact hB
  case hregs =>
    refine ⟨rfl, ?_, ?_, hcty', hlive, fun h hh => ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 (hlive h hh), hrd⟩
    · show s.regs.rbp.toBitVec.toNat = g.phs.length
      rw [hrbp, hpl]
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 a.a.cty))).toNat = a.a.cty
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcty32,
        Nat.mod_eq_of_lt (Nat.lt_trans hcty32 (by decide : (2:Nat) ^ 32 < 2 ^ 64))]
  case hxargs => trivial
  case hrep => exact hrep
  case htop => exact Nat.le_trans hφ fφt
  case hlo => exact flim
  case hneed => show a.lo.toNat + (ndi + 48) + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hracc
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
    intro s1 v σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 hx1
    have henv1 : x1.env = a.x.env := hx1.trans henv
    simp only [IAt, ipSigO]
    have hlen : g.bw.length = a.a.n := by rw [hbw, List.length_map, hpl]
    cases v with
    | none =>
      have hrax1 : s1.regs.rax.toBitVec.toNat = 0 := hres1
      xrun hk
      case ht =>
        xcut (.fin ⟨none, g.bw, σ1, x1, φ1, rt1⟩)
        · exact ⟨henv1, ⟨htsp, hrbx, hrsp, hrbp, hn32, hlimB, h14, h15, rfl, hkept, hS, hB, hex, hal⟩, hlen,
            ncc_none T hnp hM1, hrax1, hrep1, ConLecheX86.F2.Prove.F11.InstPis.igeom_trans T hgeo hgeo1, hka1, ConLecheX86.Model.Store.Ext.trans hext hext1,
            Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hrt1, hroom1⟩
        · simp only [FrameM]
          rw [hbw]
          xsep hm
      next =>
        exfalso
        have c : (BitVec.setWidth 32 s1.regs.rax.toBitVec == 0#32) = false := by assumption
        have e0 : s1.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hrax1]; rfl)
        rw [e0] at c
        exact absurd c (by decide)
    | some c =>
      obtain ⟨hrax1, hlc⟩ := hres1
      have hrax1' : s1.regs.rax.toBitVec.toNat = c := hrax1
      have hc32 : c < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hlc
      have hc1 : 1 ≤ c := ConLecheX86.Prove.F11.Crest.Canon.live_pos hrep1.1.wf hlc
      xrun hk
      case ht =>
        exfalso
        have c0 : BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 := by assumption
        have := congrArg BitVec.toNat c0
        rw [BitVec.toNat_setWidth, hrax1', Nat.mod_eq_of_lt hc32] at this
        simp only [BitVec.toNat_ofNat] at this
        rw [this] at hc1
        exact Nat.not_succ_le_zero 0 hc1
      next =>
        refine F7.wpS_callK T.V (F := ?F2) (by xtgt) hra
          (⟨a.S, a.B, a.fe, x1, σ1, φ1, false, a.lo, a.lim, ⟨a.a.p, a.a.names, a.a.us, a.a.n, c⟩⟩ :
            F7.KArgs T.V ReplaceK.RAA)
          ?hmem2 ?h142 ?h152 ?hregs2 ?hrep2 ?hn2 ?htop2 ?hlo2 ?hneed2 ?hacc2 ?hxacc2 ?harea2 ?hal2 ?hdf2 ?hret2
          ?hend2
        case hmem2 =>
          simp only [F7.KAt]
          xent
        case h142 => show s.regs.r14.toBitVec = a.S; rw [h14]; exact hS
        case h152 => show s.regs.r15.toBitVec = a.B; rw [h15]; exact hB
        case hregs2 =>
          refine ⟨rfl, ?_, ?_, hus, ?_, show a.a.n + a.a.names.length ≤ 2 ^ 64 by omega, ?_, hlc⟩
          · show (BitVec.ofNat 64 a.a.names.length).toNat = a.a.names.length
            rw [BitVec.toNat_ofNat]; omega
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 a.a.us))).toNat = a.a.us
            simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hus,
              Nat.mod_eq_of_lt (Nat.lt_trans hus (by decide : (2:Nat) ^ 32 < 2 ^ 64))]
          · exact hrbp
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = c
            simp only [BitVec.toNat_setWidth]
            rw [hrax1', Nat.mod_eq_of_lt hc32, Nat.mod_eq_of_lt (Nat.lt_trans hc32 (by decide))]
        case hrep2 => exact hrep1
        case hn2 => exact Nat.le_trans hφ1 (Nat.le_trans hφ fφt)
        case htop2 => exact Nat.le_trans hφ1 (Nat.le_trans hφ fφt)
        case hlo2 => exact flim
        case hneed2 => show a.lo.toNat + nda + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
        case hacc2 => exact hka1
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
          intro s2 r σ2 x2 φ2 hM2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
          simp only [F7.KAt]
          xrun hk
          xcut (.fin ⟨some r, g.bw, σ2, x2, φ2, rt1⟩)
          ·
            exact ⟨hgeo2.2.2.1.trans henv1,
              ⟨htsp, hrbx, hrsp, hrbp, hn32, hlimB, h14, h15, rfl, hkept, hS, hB, hex, hal⟩, hlen,
              ncc_some T hnp hM1 hM2, hres2, hrep2,
              ConLecheX86.F2.Prove.F11.InstPis.igeom_trans T (ConLecheX86.F2.Prove.F11.InstPis.igeom_trans T hgeo hgeo1) (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo2),
              ConLecheX86.F2.Prove.F7.KAcc.of_geom hka1 hgeo2, ConLecheX86.Model.Store.Ext.trans (ConLecheX86.Model.Store.Ext.trans hext hext1) hext2,
              Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ), (ConLecheX86.F2.Prove.F7.KPadsKept.trans (ConLecheX86.Model.Store.Ext.trans hext hext1) hext2 (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk) hext2_pk), hrt1, hroom1⟩
          · simp only [FrameM]
            rw [hbw]
            xsep hm

end ConLecheX86.F2.Prove.F11.Crest.Canon
