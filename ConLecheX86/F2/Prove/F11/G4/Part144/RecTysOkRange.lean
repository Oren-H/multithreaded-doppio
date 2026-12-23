import ConLecheX86.F2.Prove.F11.G4.Part144.RtoLoopLib
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchLvls
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.Code.P5GenRecTy
import ConLecheX86.F2.Prove.F11.G4.Code.P5RecTysOk
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P5Bridge
import ConLecheX86.F2.Prove.F11.G4.P5Grt
import ConLecheX86.F2.Prove.F11.G4.P5GrtEntry
import ConLecheX86.F2.Prove.F11.G4.P5GrtMeets
import ConLecheX86.F2.Prove.F11.G4.P5GrtModel
import ConLecheX86.F2.Prove.F11.G4.P5GrtRuns
import ConLecheX86.F2.Prove.F11.G4.P5GrtTailWIP
import ConLecheX86.F2.Prove.F11.G4.P5Lend
import ConLecheX86.F2.Prove.F11.G4.P5Spec
import ConLecheX86.F2.Prove.F11.G4.P7Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamRecs
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Model.Ind ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.Part144.Rto.Range
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.Part144

open ConLecheX86.F2.Prove.F11.G4.P5
open ConLecheX86.Prove.F11.G4.P5 (RtoA rtoSig CvgRep RsMiRp GrtA grtSig)
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4
open ConLecheX86.F2.Prove.F11.G4.Part144.Rto
open ConLecheX86.F2.Prove.F11.G4.Part144.Rto.Loop (lbf_hlb live_bounds)
open ConLecheX86.F2.Prove.F11.G4.P5.CodeRto (code code_eq_text b0 b1 b2 b3 b4 b5 b6)
open ConLecheX86.Prove.F11.G4T.MajorNfs (end_any')

variable (T : TierI) [XHost]

theorem range_at {k : Nat} (hk : XInfixAt code k) :
    XInfixAt b5 (k + b0.length + b1.length + b2.length + b3.length + b4.length) := by
  have hk' : XInfixAt (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6) k := hk
  exact X86WP.Loop.infix_right_at (X86WP.infix_append_left hk') (by simp only [List.length_append]; omega)

set_option maxHeartbeats 4000000 in
theorem r_range {k : Nat} (hk : XInfixAt code k) (mode : ConLeche.CheckMode) (nd nc : Nat) (hnc : nc + 80 ≤ nd)
    (hlb : (hasLooseBVarInK T nc).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (a : IArgs T RtoA) (R : SepProp) (ra : Int64) (t : MachineData) (gf : Gf T) (s : MachineData)
    (hM : LoopRegsM T mode nd a t s gf.i) (hL : LoopModel T a gf.toGh) (hD : DoneF T mode a gf)
    (hax : s.regs.rax.toBitVec = gf.hw) (hhw : hdrAt gf.x.img.us gf.gty = gf.hw)
    (htw : gf.gtw.toNat = gf.gty) (hty : gf.gty < 2 ^ 32)
    (hrc : ∃ h : gf.i < a.a.p.recs.length, a.a.p.recs[gf.i] = gf.rc) (hlv : LiveE gf.σ.store gf.gty)
    (hm : s.dmem ⊨ FvMem T a R ra t s gf) :
    Runs (Kraken.Labels.label! "ib_class_rec_tys_ok__range") s
      ((cuts T mode nd a R ra t).Tgt ((rtoC T mode nd).Outcome 0 a R ra t) (2 * (a.a.p.recs.length - gf.i))) := by
  obtain ⟨htsp, hrbx, hrbp, hiN, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩ := hM
  obtain ⟨hcwl, hcvg, hvlive, hrep, hgeo, hka, hext, hφ, hext_pk, hrtN, hroom⟩ := hL
  obtain ⟨hiR, hrcE⟩ := hrc
  obtain ⟨-, -, -, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, -, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (nd + 144) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs72 : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 72) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := harea.2.1
    omega
  have hts : t.regs.rsp.toBitVec - 72#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) (by omega)
  rw [hts] at hsr hsw
  have hS14 : s.regs.r14.toBitVec = a.S := by rw [h14]; exact hS
  have hB15 : s.regs.r15.toBitVec = a.B := by rw [h15]; exact hB
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 80) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega]
      at this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hgtwN : (BitVec.setWidth 64 (BitVec.setWidth 32 gf.gtw)).toNat = gf.gty := zx32 htw hty
  have hφa : gf.φ ≤ fuelTop := Nat.le_trans hφ hφt
  simp only [FvMem, FrameCells, ArgCells, rtoSig, Blk.cells] at hm
  have hb5 := range_at hk
  refine X86WP.Loop.region_enter_at (s := s) (m := s.dmem) hb5 (X86WP.Loop.label_head hb5 rfl) rfl hm ?_
  xrunH hk
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F11.ibC.out_end T ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 (by first | rfl | exact hdf) hkept
      (end_any' hm (by xent))
  xrunH hk
  xcallK hlb with (⟨a.S, a.B, a.fe, gf.x, gf.σ, gf.φ, false, a.lo, a.lim, ⟨0, 4294967295, gf.gty⟩⟩ :
      KArgs T.V HlbArgs) (frame := F1)
  case hmem =>
    delta ConLecheX86.F2.Prove.F7.KAt
    dsimp only
    xent
  case h14 => exact hS14
  case h15 => exact hB15
  case hregs =>
    refine ⟨rfl, rfl, ?_, hlv⟩
    first
      | exact hgtwN
      | (simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]; exact hgtwN)
      | (simp [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem]; rw [htw]; omega)
  case hrep => exact hrep
  case hn => exact hφa
  case htop => exact hφa
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nc + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hka
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept (end_any' hm' (by xent))))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
  case hret =>
  intro s1 v1 σ1 x1 φ1 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
  delta ConLecheX86.F2.Prove.F7.KAt
  dsimp only
  have hka1 : KAcc T.V a.S a.B x1 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo1
  have hlv1 : LiveE σ1.store gf.gty := hlv.ext hext1
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hlv1
  obtain ⟨hb1, hb2, hb3⟩ := live_bounds hrep1.1 hv0
  have hlenA := hrep1.1.arena.len
  have hcap := hrep1.1.wf.cap_le
  have hj : gf.gtw.toNat + 3 ≤ x1.img.us.length := by rw [htw]; exact hb2
  have hBr : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by
    rw [hB15]; exact RdOK.of_wr hka1.1.2.1
  have hSC : StoreCells2 a.B a.S x1.img = StoreCells2 s.regs.r15.toBitVec a.S x1.img := by rw [hB15]
  simp only [ConLecheX86.F2.Prove.F7.KCells]
  rw [hSC]
  simp only [StoreCells2]
  xrunH hk
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F11.ibC.out_end T ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 (by first | rfl | exact hdf) hkept
      (end_any' hm (by xent))
  obtain rfl : v1 = false := F7.resB_false hres1 (by assumption)
  have hM1' : hasLooseBVarInH 0 (2 ^ 32 - 1) gf.gty gf.σ = .ok (false, σ1) := hM1
  obtain ⟨rfl, hlbf⟩ := lbf_hlb T hrep.1.wf hlv hM1'
  have hφ1a : φ1 ≤ a.φ := Nat.le_trans hφ1 hφ
  xcut (.fv { gf with x := x1, φ := φ1, hw := hdrAt x1.img.us gf.gtw.toNat })
  · unfold FvRegs LoopRegsM LoopModel
    refine ⟨⟨?_, ?_, ?_, hiN, ?_, ?_, ?_, ?_, ?_, ?_, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩,
      ⟨hcwl, hcvg, hvlive, hrep1, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1), hka1, hext, hφ1a,
        ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk, hrtN, hroom⟩,
      hD, ?_, (by show hdrAt x1.img.us gf.gty = hdrAt x1.img.us gf.gtw.toNat; rw [htw]), htw, hty,
      ⟨hiR, hrcE⟩, hlv, hlbf⟩
    · first | exact htsp | (simp; exact htsp)
    · first | exact hrbx | (simp; exact hrbx)
    · first | exact hrbp | (simp; exact hrbp)
    · first | exact hr12 | (simp; exact hr12)
    · first | exact hr13 | (simp; exact hr13)
    · first | exact h14 | (simp; exact h14)
    · first | exact h15 | (simp; exact h15)
    · first | exact hdf | rfl | simp [hdf]
    · first | exact hkept | (simp; exact hkept)
    · have e : gf.gtw.toNat * 4 % 18446744073709551616 / 4 = gf.gtw.toNat := by omega
      first | rfl | (simp [hdrAt]; rw [e]) | (simp only [hdrAt, e]) | (simp [hdrAt, e]) | (simp [hdrAt] at *; omega)
  · simp only [FvMem, FrameCells, ArgCells, rtoSig, Blk.cells, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
    rw [hB15] at hm
    xsep hm
  · show 2 * (a.a.p.recs.length - gf.i) - 1 < 2 * (a.a.p.recs.length - gf.i)
    omega

end ConLecheX86.F2.Prove.F11.G4.Part144.Rto.Range
