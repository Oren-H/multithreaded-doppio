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
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.MipEntry
import ConLecheX86.F2.Prove.F7.MipFast

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P0bCuts
open_if_ns ConLecheX86.Prove.F11.G4.P0bCuts
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P0bCuts

open_if_ns ConLecheX86.Prove.F11.G4.P0b
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P0b
open ConLecheX86.F2.Prove.F11.G4.P0bCode (code)

set_option linter.unusedSectionVars false

variable [XHost] (T : TierI)

theorem cl_dom_pf {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (har : (absRangeK T nd).Meets 0 (Kraken.Labels.label! "abs_range"))
    (a : IArgs T ClA) (R : SepProp) (ra : Int64) (t : MachineData) (g : CG T) :
    (ccuts T nd a R ra t).Region ((closeLamsC T nd).Outcome 0 a R ra t) (.dom g) := by
  have hk := ConLecheX86.F2.Prove.F11.G4.P0bCuts.clCode_of hk
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs0, hacc0⟩, hal, hrep, hgeo, hka, hext,
    hφ, hext_pk, hrl, hroom, hwl, hlbs, hlb, hlds, hdsw⟩, h13, hkn, hdl, hdone⟩ := hpre
  obtain ⟨-, -, ⟨-, -, -, -, hn62, -, -⟩, -, hφt, hlim, hneed, -⟩ := id hargs0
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
  have hrl' : a.rt.toNat + 4 * a.a.bs.length ≤ a.rl.toNat := by
    simp only [ConLecheX86.F2.Prove.F11.G4.P0bCuts.clR] at hrl; unfold round8 at hrl; lia
  generalize hO : (closeLamsC T nd).Outcome 0 a R ra t = O
  simp only [ConLecheX86.F2.Prove.F11.G4.P0bCuts.clMem, HsRO]
  refine ConLecheX86.Prove.F11.G4.P0bCuts.wpS_sat_ex (by
    conv => lhs; simp only [sepExists_sepConj, sepConj_sepExists]
    exact entails_refl _) (fun vs => ?_)
  refine ConLecheX86.Prove.F11.G4.P0bCuts.wpS_sat_pure (by
    conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
    exact entails_refl _) (fun hvs => ?_)
  obtain ⟨hvm, hvr⟩ := hvs
  have hvl : vs.length = a.a.bs.length := by rw [← hvm, List.length_map]
  xrun hk
  ·
    rename_i hne
    have hlt : g.k < a.a.bs.length := by
      have h1 : s.regs.r13.toBitVec ≠ s.regs.rbp.toBitVec := by simpa using hne
      have h2 : g.k ≠ a.a.bs.length := fun h => h1 (BitVec.eq_of_toNat_eq (by rw [h13, hbp, h]))
      lia
    have haddrL : (s.regs.rbx.toBitVec + s.regs.r13.toBitVec * 4#64 - a.a.L).toNat = 4 * g.k := by
      rw [hbx, X86WP.bv_add_sub_cancel_left, BitVec.toNat_mul, h13, BitVec.toNat_ofNat]; lia
    have hrdL : RdOK (s.regs.rbx.toBitVec + s.regs.r13.toBitVec * 4#64) 4 :=
      hvr.within (by rw [haddrL, hvl]; lia)
    refine ConLecheX86.Prove.F11.G4.P0bCuts.wpS_rd (ConLecheX86.Prove.F11.G4.P0bCuts.rd32RO_at (by xent) haddrL (by rw [hvl]; exact hlt)) (fun r0 => ?_)
    xrun hk
    have hvk : (vs.getD g.k 0#32).toNat = a.a.bs.getD g.k 0 := by
      rw [← hvm, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      rcases vs[g.k]? with _ | v <;> rfl
    have hlk : LiveE g.σ.store (a.a.bs.getD g.k 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact hlbs _ (List.getElem_mem hlt)
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea0.below (n := 64) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    xcallK har with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim, ⟨a.a.bs.getD g.k 0, a.a.i, g.k, 0⟩⟩ :
      KArgs T.V ArA) (frame := F1)
    case hmem => delta ConLecheX86.F2.Prove.F7.KAt; dsimp only; xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      refine ⟨?_, h12, h13, rfl, hlk⟩
      show (BitVec.setWidth 64 (vs.getD g.k 0#32)).toNat = _
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (vs.getD g.k 0#32).isLt (by decide)), hvk]
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφt
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact hka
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
      intro s1 d σ1 x1 φ1 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      delta ConLecheX86.F2.Prove.F7.KAt
      dsimp only
      xrun hk
      dsimp only at hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      have hr1 : s1.regs.rax.toBitVec.toNat = d := hres1.1
      have hd32 : d < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hres1.2
      have hidx : (s.regs.r13.toBitVec * 4#64).toNat / 4 = g.k := by
        rw [BitVec.toNat_mul, h13, BitVec.toNat_ofNat]; lia
      xcut (.dom ⟨g.k + 1, σ1, x1, φ1, g.ds ++ [d], g.ws.set g.k (BitVec.setWidth 32 s1.regs.rax.toBitVec)⟩)
      · refine ⟨⟨hsp, hbx, hbp, h12, h14, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs0, hacc0⟩, hal, hrep1,
          ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1), ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo1, hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hrl,
          hroom, by rw [List.length_set]; exact hwl, fun h hh => LiveE.ext hext1 (hlbs h hh), LiveE.ext hext1 hlb,
          ?_, ?_⟩, ?_, hlt, by simp [hdl], ?_⟩
        · intro d' hd'
          rcases List.mem_append.mp hd' with h1 | h1
          · exact LiveE.ext hext1 (hlds _ h1)
          · rw [List.mem_singleton.mp h1]; exact hres1.2
        · intro j hj
          rw [List.length_append, List.length_singleton, hdl] at hj
          rw [List.length_set]
          refine ⟨by lia, ?_⟩
          rcases Nat.lt_or_ge j g.k with hjk | hjk
          · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by lia), ← List.getD_eq_getElem?_getD,
              (hdsw j (by lia)).2, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by lia)]
          · have e : j = g.k := by lia
            subst e
            rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by lia), Option.getD_some,
              List.getD_eq_getElem?_getD, List.getElem?_append_right (by lia), hdl, Nat.sub_self]
            simp only [List.getElem?_cons_zero, Option.getD_some, BitVec.toNat_setWidth, hr1]
            exact Nat.mod_eq_of_lt (ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hres1.2)
        · show (s.regs.r13.toBitVec + 1#64).toNat = g.k + 1
          rw [BitVec.toNat_add, h13]; simp only [BitVec.toNat_ofNat]; lia
        · intro v σ' h
          exact hdone v σ' (by rw [domRest_step' T a g.k g.ds hlt hM1]; exact h)
      · rw [hidx] at hm
        simp only [ConLecheX86.F2.Prove.F11.G4.P0bCuts.clMem]
        rw [ConLecheX86.Prove.F11.G4.P0bCuts.hsRO_eq_of hvm hvr]
        xsep hm
      · lia
  ·
    rename_i heq _
    have hkn' : g.k = a.a.bs.length := by
      have := congrArg BitVec.toNat heq
      rw [h13, hbp] at this; exact this
    have hb32 : a.a.body < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hlb
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea0.below (n := 64) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    xcallK har with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim, ⟨a.a.body, a.a.i, a.a.bs.length, 0⟩⟩ :
      KArgs T.V ArA) (frame := F2)
    case hmem => delta ConLecheX86.F2.Prove.F7.KAt; dsimp only; xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      refine ⟨?_, h12, hbp, rfl, hlb⟩
      show (BitVec.setWidth 64 (BitVec.ofNat 32 a.a.body)).toNat = _
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb32,
        Nat.mod_eq_of_lt (Nat.lt_trans hb32 (by decide))]
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφt
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact hka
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
      intro s1 b σ1 x1 φ1 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      delta ConLecheX86.F2.Prove.F7.KAt
      dsimp only
      xrun hk
      dsimp only at hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      have hr1 : s1.regs.rax.toBitVec.toNat = b := hres1.1
      xcut (.lams ⟨g.k, σ1, x1, φ1, g.ds, g.ws⟩ b)
      · refine ⟨⟨hsp, hbx, hbp, h12, h14, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs0, hacc0⟩, hal, hrep1,
          ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1), ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo1, hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hrl,
          hroom, hwl, fun h hh => LiveE.ext hext1 (hlbs h hh), LiveE.ext hext1 hlb,
          fun d' hd' => LiveE.ext hext1 (hlds d' hd'), hdsw⟩, h13, hkn, by rw [hdl, hkn'], hr1, hres1.2, ?_⟩
        show CDone T a (lamsFold T (g.ds.take g.k) b) σ1
        intro v σ' h
        rw [List.take_of_length_le (by lia)] at h
        rw [hkn'] at hdone
        exact hdone v σ' (by rw [domRest_done, RM.bind_ok hM1]; exact h)
      · simp only [ConLecheX86.F2.Prove.F11.G4.P0bCuts.clMem]
        rw [ConLecheX86.Prove.F11.G4.P0bCuts.hsRO_eq_of hvm hvr]
        xsep hm
      · lia

end ConLecheX86.F2.Prove.F11.G4.P0bCuts
