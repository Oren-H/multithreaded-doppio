import ConLecheX86.F2.Prove.F11.G4.P0bCLFacts
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bCuts
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.P0bCLLams150
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.MipEntry
import ConLecheX86.F2.Prove.F7.MipFast

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P0bCLLams150
open_if_ns ConLecheX86.Prove.F11.G4.P0bCLLams150
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4

open_if_ns ConLecheX86.Prove.F11.G4.P0b
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P0b
open_if_ns ConLecheX86.Prove.F11.G4.P0bCuts
open_if_ns ConLecheX86.F2.Prove.F11.G4.P0bCuts
open ConLecheX86.F2.Prove.F11.G4.P0bCode (code)

set_option linter.unusedSectionVars false

variable [XHost]

/-! ## Helpers of the `done` block -/

variable (T : TierI)

set_option maxHeartbeats 4000000 in
/-- **Region `lams` of `ib_close_lams`**: the lam loop and the `done` block (the room given back, the return). -/
theorem cl_lams_pf {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hlam : (mkLamK T.V nd).Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (a : IArgs T ClA) (R : SepProp) (ra : Int64) (t : MachineData) (g : CG T) (acc : Handle) :
    (ccuts T nd a R ra t).Region ((closeLamsC T nd).Outcome 0 a R ra t) (.lams g acc) := by
  have hk := ConLecheX86.F2.Prove.F11.G4.P0bCuts.clCode_of hk
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs0, hacc0⟩, hal, hrep, hgeo, hka, hext,
    hφ, hext_pk, hrl, hroom, hwl, hlbs, hlb, hlds, hdsw⟩, h13, hkn, hdl, hrax, hacl, hdone⟩ := hpre
  obtain ⟨-, -, ⟨-, -, -, -, hn62, -, -⟩, -, hφt, hlim, hneed, hroom0⟩ := id hargs0
  obtain ⟨-, hra, -, harea⟩ := id hacc0
  have hneed' : a.lo.toNat + (nd + 64) ≤ t.regs.rsp.toBitVec.toNat := by rw [← hs0]; exact hneed
  have hr0 := t.regs.rsp.toBitVec.isLt
  have hsr : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 56 := by
    have h1 := hneed'
    rw [hsp, BitVec.toNat_add, BitVec.toNat_ofNat] at h1 ⊢
    lia
  have harea0 : StackArea a.lo t.regs.rsp.toBitVec := by rw [← hs0]; exact harea
  obtain ⟨hsrd, hswr⟩ := harea0.guard (slack := 56) (by lia)
  have hwD : WrOK a.rt (a.rl.toNat - a.rt.toNat) := hra.2.2.2
  have hrdD0 : RdOK a.rt (a.rl.toNat - a.rt.toNat) := RdOK.of_wr hwD
  have hrl' : a.rt.toNat + 4 * a.a.bs.length ≤ a.rl.toNat := by
    simp only [ConLecheX86.F2.Prove.F11.G4.P0bCuts.clR] at hrl; unfold round8 at hrl; lia
  have h4n : 4 * a.a.bs.length ≤ clR T a := by simp only [ConLecheX86.F2.Prove.F11.G4.P0bCuts.clR]; unfold round8; lia
  have hS14 : s.regs.r14.toBitVec = a.S := by rw [h14]; exact hS
  have hw944 : WrOK (s.regs.r14.toBitVec + 944#64) 8 := by rw [hS14]; exact hra.2.1
  have hr944 : RdOK (s.regs.r14.toBitVec + 944#64) 8 := RdOK.of_wr hw944
  have hacc32 : acc < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hacl
  generalize hO : (closeLamsC T nd).Outcome 0 a R ra t = O
  simp only [ConLecheX86.F2.Prove.F11.G4.P0bCuts.clMem, IbRoom]
  rw [← hS14]
  xrun hk
  ·
    have hne : (s.regs.r13.toBitVec == 0#64) = false := by assumption
    have hpos : 0 < g.k := by
      rcases Nat.eq_zero_or_pos g.k with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [h13, h]; rfl)) (beq_eq_false_iff_ne.1 hne)
      · exact h
    have hklt : g.k - 1 < g.ds.length := by lia
    have hr13 : (s.regs.r13.toBitVec - 1#64).toNat = g.k - 1 := by
      have := s.regs.r13.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      lia
    have haddrD : (a.rt + (s.regs.r13.toBitVec - 1#64) * 4#64 - a.rt).toNat = 4 * (g.k - 1) := by
      rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_mul, hr13, BitVec.toNat_ofNat]; lia
    have hrdD : RdOK (a.rt + (s.regs.r13.toBitVec - 1#64) * 4#64) 4 :=
      hrdD0.within (by rw [haddrD]; lia)
    obtain ⟨-, hwd⟩ := hdsw (g.k - 1) hklt
    have hdm : g.ds.getD (g.k - 1) 0 = g.ds[g.k - 1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt, Option.getD_some]
    have hdlive : LiveE g.σ.store (g.ds.getD (g.k - 1) 0) := by
      rw [hdm]; exact hlds _ (List.getElem_mem hklt)
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea0.below (n := 64) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    refine ConLecheX86.Prove.F11.G4.P0bCuts.wpS_rd (ConLecheX86.Prove.F11.G4.P0bCuts.rd32_at (by xent) haddrD (by lia)) (fun r0 => ?_)
    xrun hk
    xcallK hlam with (⟨s.regs.r14.toBitVec, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim,
      ⟨g.ds.getD (g.k - 1) 0, acc⟩⟩ : KArgs T.V HH) (frame := F1)
    case hmem => delta ConLecheX86.F2.Prove.F7.KAt; dsimp only; xent
    case h14 => first | rfl | (rw [h14]; exact hS)
    case h15 => rw [h15]; exact hB
    case hregs =>
      refine ⟨?_, ?_, hdlive, hacl⟩
      · show (BitVec.setWidth 64 (g.ws.getD (g.k - 1) 0#32)).toNat = _
        rw [BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (Nat.lt_trans (g.ws.getD (g.k - 1) 0#32).isLt (by decide)), hwd]
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat = acc
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hrax, Nat.mod_eq_of_lt hacc32,
          Nat.mod_eq_of_lt (Nat.lt_trans hacc32 (by decide))]
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφt
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => rw [hS14]; exact hka
    case hxacc => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl ?_)
      rw [← hO]
      refine ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · exact ConLecheX86.Prove.F11.G4.P0bCuts.end_any' hm' (by xent)
    case hret =>
      intro s1 v1 σ1 x1 φ1 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      delta ConLecheX86.F2.Prove.F7.KAt
      dsimp only
      xrun hk
      dsimp only at hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      have hr1 : s1.regs.rax.toBitVec.toNat = v1 := hres1.1
      xcut (.lams ⟨g.k - 1, σ1, x1, φ1, g.ds, g.ws⟩ v1)
      · refine ⟨⟨hsp, hbx, hbp, h12, h14, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs0, hacc0⟩, hal, hrep1,
          ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1), ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo1, hext.trans hext1,
          Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hrl, hroom, hwl, fun h hh => LiveE.ext hext1 (hlbs h hh), LiveE.ext hext1 hlb,
          fun d' hd' => LiveE.ext hext1 (hlds d' hd'), hdsw⟩, hr13,
          show g.k - 1 ≤ a.a.bs.length by lia, hdl, hr1, hres1.2, ?_⟩
        intro v σ' h
        refine hdone v σ' ?_
        have hmk : @internEF2 RState T.I (.lam (g.ds[g.k - 1]) acc) g.σ = .ok (v1, σ1) := by
          rw [tier_internE T, ← hdm]
          exact hM1
        rw [show g.ds.take g.k = g.ds.take ((g.k - 1) + 1) by rw [show g.k - 1 + 1 = g.k by lia],
          lamsFold_take_succ T g.ds (g.k - 1) hklt acc hmk]
        exact h
      · simp only [ConLecheX86.F2.Prove.F11.G4.P0bCuts.clMem, IbRoom]
        rw [← hS14]
        xsep hm
      · lia
  ·
    have hz : s.regs.r13.toBitVec = 0#64 := by assumption
    have hk0 : g.k = 0 := by rw [← h13, hz]; rfl
    xend
    rw [← hO]
    have hmodel : clM T a a.σ = .ok (acc, g.σ) := by
      refine hdone acc g.σ ?_
      rw [hk0, List.take_zero]
      rfl
    refine ConLecheX86.F2.Prove.F11.ibC.out_ret T acc g.σ g.x g.φ a.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨hmodel, ⟨?_, hacl⟩, hrep, hgeo, hka, hext, hφ, hext_pk, Nat.le_refl _, hroom0⟩ ?_
    · show s.regs.rsp.toBitVec + 64#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat = acc
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hrax, Nat.mod_eq_of_lt hacc32,
        Nat.mod_eq_of_lt (Nat.lt_trans hacc32 (by decide))]
    · have hm2 := ConLecheX86.Prove.F11.G4.P0bCLLams150.words_to_region (n := a.a.bs.length) hwl (by lia) (Satisfies.mono (by xent) hm)
      simp only [closeLamsSig, IbRoom, pure_true, emp_sepConj]
      rw [← hS14, hsp,
        ConLecheX86.Prove.F11.G4.P0bCLLams150.frame7s (lo := a.lo) (r := s.regs.rsp.toBitVec) (by rw [← hsp]; lia),
        ConLecheX86.Prove.F11.G4.P0bCLLams150.split44 s.regs.rsp.toBitVec, ConLecheX86.Prove.F11.G4.P0bCLLams150.room_split h4n hrl]
      xsep hm2

end ConLecheX86.F2.Prove.F11.G4.P0bCLLams150
