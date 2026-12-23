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
theorem r_finK {k : Nat} (hk : XInfixAt CrestCode.code k) (nd : Nat) (hnd : 72 ≤ nd)
    (a : IArgs T CCA) (R : SepProp) (ra : Int64) (t : MachineData) (g : FG T) :
    (cutsK T nd a R ra t).Region ((nccKC T nd).Outcome 0 a R ra t) (.fin g) := by
  xenter hk
  obtain ⟨henv, hfr, hfg⟩ := hpre
  obtain ⟨f13, fsp, flim, flimsp, fφt, farea, fwb, fw13, fal⟩ := fr_facts T hnd hfr
  obtain ⟨hbl, hncc, hres, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ := hfg
  have hfr0 := hfr
  obtain ⟨htsp, hrbx, hrsp, hrbp, hn32, hlimB, h14, h15, hdf, hkept, hS, hB, hex, hal⟩ := hfr0
  simp only [FrameM]
  xrun hk
  xend
  refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T g.o g.σ g.x g.φ g.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
    ⟨hncc, hres, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ henv ?_
  · show s.regs.r13.toBitVec + 80#64 = t.regs.rsp.toBitVec + 8#64
    rw [htsp]; bv_omega
  · simp only [ccSig, ccSig0]
    rw [htsp]
    rw [hrsp, hrbx] at hm
    have hb := ConLecheX86.Prove.F11.Crest.Canon.back_frame (lo := a.lo) (f := s.regs.r13.toBitVec) hbl (bufSz_ge a.a.n) (by omega) (by omega)
      (BitVec.ofNat 64 a.a.cty) (BitVec.ofNat 64 a.a.us) (BitVec.ofNat 64 a.a.names.length) a.a.p
      t.regs.r13.toBitVec t.regs.r12.toBitVec t.regs.rbp.toBitVec t.regs.rbx.toBitVec
    refine Satisfies.mono ?_ hm
    refine SepProp.entails_trans ?_ (sepConj_mono (pointsTo64_memRegion _ ra.toBitVec) (sepConj_mono_left
      (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right hb)))))))
    xent

end ConLecheX86.F2.Prove.F11.Crest.Canon
