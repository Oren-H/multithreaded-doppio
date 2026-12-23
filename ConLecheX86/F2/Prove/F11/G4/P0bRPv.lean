import ConLecheX86.F2.Prove.F11.G4.P0bRPvLib
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bCLFacts
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bCuts
import ConLecheX86.F2.Prove.F11.G4.P0bGFacts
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
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P0bRPv
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4

open ConLecheX86.Prove.F11.G4.P0b hiding closeLamsC genRuleC
open ConLecheX86.Prove.F11.G4.P0b hiding closeLamsC genRuleC
open ConLecheX86.F2.Prove.F11.G4.P0b ConLecheX86.F2.Prove.F11.G4.P0bCuts
open ConLecheX86.Prove.F11.G4.P0bCuts hiding CCut CDone CFrame CG CallsRegs Cp1Regs Cp2Regs DomRegs GCut GDone GFrame GG GHit GState HitRegs LamsRegs PvRegs RofRegs callsMeas callsRm ccuts clCode clCode_of clM clMem clR closeLamsGo_eq cpRm domRest domRest_done domRest_step domRest_step' domRest_zero domsGo domsGo_length gMem gSlots gcuts grFromCalls grFromPV grM grTail lamsFold lamsFold_snoc lamsFold_take_succ nF pvF pvRm rP rofRm
open ConLecheX86.Prove.F11.G4.P0bCuts hiding CCut CDone CFrame CG CallsRegs Cp1Regs Cp2Regs DomRegs GCut GDone GFrame GG GHit GState HitRegs LamsRegs PvRegs RofRegs callsMeas callsRm ccuts clCode clCode_of clM clMem clR closeLamsGo_eq cpRm domRest domRest_done domRest_step domRest_step' domRest_zero domsGo domsGo_length gMem gSlots gcuts grFromCalls grFromPV grM grTail lamsFold lamsFold_snoc lamsFold_take_succ nF pvF pvRm rP rofRm
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4
open ConLecheX86.F2.Prove.F11.G4.P0bCode (code code_eq_text)
open ConLecheX86.Prove.F11.G4.P0bCode (c0 c1 c2 c3 c4 g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17
  g18 g19)

variable [XHost]

variable (T : TierI)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem gr_pv {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsv : (ConLecheX86.F2.Prove.F11.G4.P1.slotVarC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_slot_var"))
    (a : IArgs T GrA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GG T) :
    (gcuts T nd a R ra t).Region ((genRuleC T nd).Outcome 0 a R ra t) (.pv g) := by
  have hk' := gCode_of hk
  xenter hk'
  obtain ⟨⟨htsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hlwl, hlw0⟩,
    ⟨hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, ⟨hs, hhit, hnohit, hfvl, hwsl, hfvlive, hwslive, hlw1⟩,
    hlw7, hile, hpvl, hpvlive, hw32l, hinP, hpre32, hdone⟩ := hpre
  obtain ⟨-, -, ⟨hdi, hsi, hdx, hcx, hr8, hr9, hnrc, -, hlvls, hglive, hcct, hnames⟩, hrep0, hφt, hlim, hneed, hroom0⟩ :=
    id hargs
  obtain ⟨hka0, hra0, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (nd + 224) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs152 : s.regs.rsp.toBitVec.toNat + 152 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 152) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    have := harea.2.1
    omega
  have hts : t.regs.rsp.toBitVec - 152#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 152) (by omega)
  rw [hts] at hsr hsw
  simp only [gMem, gFrameMem, genRuleSig, GRO, GROw]
  rw [← hbx]
  refine wpS_sat_fact (pa_r (pa_r (pa_r (pa_r (pa_l (pa_l pa_here)))))) (fun hG => ?_)
  obtain ⟨hgok, hrdG, hslots, hfits, hrdRD, hrdSA⟩ := hG
  have hgwl : a.a.q.gw.length = 8 := hgok.len
  have hnP : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 0 0#64 >>> 0))).toNat = a.a.g.nP := by
    rw [tn64_32, BitVec.ushiftRight_zero]; exact hgok.np
  have hrP : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 6 0#64 >>> 32))).toNat = rP T a := by
    rw [tn64_32]; exact hgok.npre
  have hwP : WrOK (g.lw.getD 4 0#64) (4 * rP T a) := by
    obtain ⟨hP1, hP2⟩ := hinP
    have := hroom.le2
    refine hra0.2.2.2.within ?_
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    omega
  xrun hk'
  case h.h.h.hf.h.h.hf.h =>
    rename_i hne hlt
    have hGall : GOK a.a.g a.a.q.gw ∧ RdOK s.regs.rbx.toBitVec 64 ∧ a.a.q.rd.slots = a.a.g.slots ∧
        G4T.MinorSlot.RdFits a.a.q.rd a.a.q.Ps ∧ RdOK (gRD a.a.q.gw) 24 ∧
        RdOK a.a.q.SA (24 * a.a.q.rd.slots.length) := ⟨hgok, hrdG, hslots, hfits, hrdRD, hrdSA⟩
    rw [pure_sepConj_of_true hGall, hsRO_sub (gParams a.a.q.gw) a.a.g.params, roomHas_sub]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine wpS_sat_ex (entails_refl _) fun ⟨J, hJ⟩ => wpS_sat_ex (entails_refl _) fun ⟨vsP, hvsP, hrdP⟩ => ?_
    dsimp only
    simp only [pvRm, st_w32]
    have hilt : g.i < a.a.g.nP := by
      rw [← hlw7, ← hnP]; exact (BitVec.ult_iff_lt).1 (by simpa using hlt)
    have hvl : vsP.length = a.a.g.nP := by rw [← hgok.nparams, ← hvsP, List.length_map]
    have hj : (g.lw.getD 7 0#64).toNat < vsP.length := by rw [hlw7, hvl]; exact hilt
    have hirP : g.i < rP T a := by
      have : g.lw.getD 7 0#64 ≠ BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 6 0#64 >>> 32)) := by
        simpa using hne
      have h2 : g.i ≠ rP T a := by
        intro h; apply this; apply BitVec.eq_of_toNat_eq; rw [hlw7, hrP, h]
      omega
    have hiw : (g.lw.getD 7 0#64).toNat < g.w32.length := by rw [hlw7, hw32l]; exact hirP
    have hwPi : WrOK (g.lw.getD 4 0#64 + g.lw.getD 7 0#64 * 4#64) 4 := by
      refine hwP.within ?_
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_mul, hlw7]
      simp only [BitVec.toNat_ofNat]
      omega
    rw [ConLecheX86.Prove.F9.words32RO_splitB _ _ _ hj]
    xrun hk'
    xcut (.pv (pvNext T g g.σ g.x g.φ g.rt (a.a.g.params.getD g.i 0) (vsP.getD g.i 0#32)))
    case pre =>
      have hv : g.i < a.a.g.params.length := by rw [hgok.nparams]; exact hilt
      have hmemP : a.a.g.params.getD g.i 0 ∈ a.a.g.params := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]
        exact List.getElem_mem hv
      have hvj : g.i < vsP.length := by omega
      refine pvRegs_next T ⟨⟨htsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16,
          hlwl, hlw0⟩, ⟨hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, ⟨hs, hhit, hnohit, hfvl, hwsl, hfvlive, hwslive,
          hlw1⟩, hlw7, hile, hpvl, hpvlive, hw32l, hinP, hpre32, hdone⟩ rfl rfl rfl rfl rfl rfl rfl hdf hkept hirP
        (hrP ▸ BitVec.isLt _) (pvF_lt T a.a.g hilt hgok.nparams g.σ) hrep (ConLecheX86.F2.Prove.F11.IGeom.refl T g.x) hka
        (Store.Ext.refl _) (Nat.le_refl _) (fun _ _ _ => rfl) (Nat.le_refl _) hroom ((hglive.params _ hmemP).ext hext) ?_
      rw [← hvsP]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvj]
    case mem =>
      have hJ' : pvRm T (pvNext T g g.σ g.x g.φ g.rt (a.a.g.params.getD g.i 0) (vsP.getD g.i 0#32)) ∗ J ⊢
          memRegion a.rt (g.rt.toNat - a.rt.toNat) := by
        simp only [pvRm, pvNext]
        rw [lw_set_ne _ _ (by decide), lw_set_ne _ _ (by decide), lw_set_ne _ _ (by decide)]
        simp only [pvRm] at hJ
        rw [← sepConj_assoc (P1.HsOut _ _) (P1.HsOut _ _)] at hJ ⊢
        exact w32_room_swap (by rw [List.length_set]) hJ
      simp only [gMem, gFrameMem, genRuleSig, GRO, GROw]
      rw [← hbx, pure_sepConj_of_true hGall, hsRO_sub (gParams a.a.q.gw) a.a.g.params, roomHas_sub]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine sat_ex.2 ⟨⟨J, hJ'⟩, sat_ex.2 ⟨⟨vsP, hvsP, hrdP⟩, ?_⟩⟩
      dsimp only
      simp only [pvRm, pvNext, st_w32]
      rw [lw_set_ne _ _ (by decide), lw_set_ne _ _ (by decide), lw_set_ne _ _ (by decide),
        ConLecheX86.Prove.F9.words32RO_splitB _ _ _ hj]
      simp only [hlw7] at hm ⊢
      xsep hm
    case meas =>
      show 2 ^ 100 + rP T a - (g.i + 1) < 2 ^ 100 + rP T a - g.i
      omega
  case ht.h.h.h =>
    rename_i hne hge
    have hnlt : ¬ g.i < a.a.g.nP := by
      intro h
      have h2 : (g.lw.getD 7 0#64).ult (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 0 0#64 >>> 0))) =
          true := by
        rw [BitVec.ult_iff_lt, BitVec.lt_def, hlw7, hnP]; exact h
      rw [h2] at hge; simp at hge
    have hirP : g.i < rP T a := by
      have : g.lw.getD 7 0#64 ≠ BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 6 0#64 >>> 32)) := by
        simpa using hne
      have h2 : g.i ≠ rP T a := by
        intro h; apply this; apply BitVec.eq_of_toNat_eq; rw [hlw7, hrP, h]
      omega
    have hrP32 : rP T a < 2 ^ 32 := by rw [← hrP, tn64_32]; exact BitVec.isLt _
    rw [roomHas_sub]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine wpS_sat_ex (entails_refl _) fun ⟨J, hJ⟩ => ?_
    dsimp only
    simp only [pvRm, st_w32]
    have hiw : (g.lw.getD 7 0#64).toNat < g.w32.length := by rw [hlw7, hw32l]; exact hirP
    have hwPi : WrOK (g.lw.getD 4 0#64 + g.lw.getD 7 0#64 * 4#64) 4 := by
      refine hwP.within ?_
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_mul, hlw7]
      simp only [BitVec.toNat_ofNat]
      omega
    have hsub : (g.lw.getD 7 0#64 - BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 0 0#64 >>> 0))).toNat =
        g.i - a.a.g.nP := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hlw7, hnP]; omega), hlw7, hnP]
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 160) (by omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 160 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega]
        at this
    have hS' : s.regs.r14.toBitVec = a.S := by rw [h14]; exact hS
    have hB' : s.regs.r15.toBitVec = a.B := by rw [h15]; exact hB
    xcallI hsv with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
        ⟨s.regs.rbx.toBitVec, a.a.g, a.a.q, g.i - a.a.g.nP⟩⟩ : IArgs T P1.GA) (frame := F1)
    case hmem => delta IAt P1.slotVarSig; dsimp only; simp only [GRO, GROw]; xent
    case h14 => exact hS'
    case h15 => exact hB'
    case hregs => exact ⟨rfl, hsub, by show g.i - a.a.g.nP < 2 ^ 32; omega⟩
    case hrep => exact hrep
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + (nd + 16) + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hroom => exact hroom
    case hacc => exact hka
    case hracc => exact hra0.mono hrt hroom.le2
    case hxacc => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · exact end_any' hm' (by xent)
    case hret =>
      intro s1 v σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
      have hr1 : s1.regs.rax.toBitVec.toNat = v := hres1.1
      have hw : (BitVec.setWidth 32 s1.regs.rax.toBitVec).toNat = v := by
        rw [BitVec.toNat_setWidth, hr1]; exact Nat.mod_eq_of_lt (ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hres1.2)
      delta IAt P1.slotVarSig
      dsimp only
      simp only [GRO, GROw]
      xrun hk'
      xcut (.pv (pvNext T g σ1 x1 φ1 rt1 v (BitVec.setWidth 32 s1.regs.rax.toBitVec)))
      case pre =>
        refine pvRegs_next T ⟨⟨htsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩,
            hal16, hlwl, hlw0⟩, ⟨hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, ⟨hs, hhit, hnohit, hfvl, hwsl, hfvlive,
            hwslive, hlw1⟩, hlw7, hile, hpvl, hpvlive, hw32l, hinP, hpre32, hdone⟩ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
          (by rfl) (by rfl) (by first | rfl | exact hdf) (by exact hkept) hirP (hrP ▸ BitVec.isLt _) ?_ hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 hres1.2 hw
        rw [pvF_ge T a.a.g hnlt]; exact hM1
      case mem =>
        have hJs : pvRm T (pvNext T g σ1 x1 φ1 rt1 v (BitVec.setWidth 32 s1.regs.rax.toBitVec)) ∗ J ⊢
            memRegion a.rt (g.rt.toNat - a.rt.toNat) := by
          simp only [pvRm, pvNext]
          rw [lw_set_ne _ _ (by decide), lw_set_ne _ _ (by decide), lw_set_ne _ _ (by decide)]
          simp only [pvRm] at hJ
          rw [← sepConj_assoc (P1.HsOut _ _) (P1.HsOut _ _)] at hJ ⊢
          exact w32_room_swap (by rw [List.length_set]) hJ
        have hJ' := room_grow hrt hrt1 hJs
        simp only [gMem, gFrameMem, genRuleSig, GRO, GROw]
        rw [← hbx, roomHas_sub]
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
        refine sat_ex.2 ⟨⟨J ∗ memRegion g.rt (rt1.toNat - g.rt.toNat), hJ'⟩, ?_⟩
        dsimp only
        simp only [pvRm, pvNext, st_w32]
        rw [lw_set_ne _ _ (by decide), lw_set_ne _ _ (by decide), lw_set_ne _ _ (by decide)]
        simp only [hlw7] at hm ⊢
        xsep hm
      case meas =>
        show 2 ^ 100 + rP T a - (g.i + 1) < 2 ^ 100 + rP T a - g.i
        omega
  case ht =>
    rename_i heq
    have hgi : g.i = rP T a := by rw [← hlw7, heq]; exact hrP
    have hGall : GOK a.a.g a.a.q.gw ∧ RdOK s.regs.rbx.toBitVec 64 ∧ a.a.q.rd.slots = a.a.g.slots ∧
        G4T.MinorSlot.RdFits a.a.q.rd a.a.q.Ps ∧ RdOK (gRD a.a.q.gw) 24 ∧
        RdOK a.a.q.SA (24 * a.a.q.rd.slots.length) := ⟨hgok, hrdG, hslots, hfits, hrdRD, hrdSA⟩
    rw [pure_sepConj_of_true hGall, roomHas_sub, cctRO_sub, ← hbp]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine wpS_sat_ex (entails_refl _) fun ⟨J, hJ⟩ => wpS_sat_ex (entails_refl _) fun ⟨cw, hcw, hrdX, hrdK⟩ => ?_
    dsimp only
    simp only [pvRm, st_w32]
    have hcwl : cw.length = 3 := hcw.len
    have hnf32 : nF T a < 2 ^ 32 := by have := (hi32 cw 0).isLt; rw [hcw.nf] at this; exact this
    have hS' : s.regs.r14.toBitVec = a.S := by rw [h14]; exact hS
    have hn4 : (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)) <<< 2).toNat = 4 * nF T a := by
      rw [BitVec.toNat_shiftLeft, tn64_32, Nat.shiftLeft_eq]
      have h := hcw.nf
      rw [show (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)).toNat = nF T a from h]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have hr0 := s.regs.rsp.toBitVec.isLt
    have hlo' : s.regs.rsp.toBitVec - BitVec.ofNat 64 (s.regs.rsp.toBitVec.toNat - a.lo.toNat) = a.lo := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hr8b : round8 (4 * nF T a) ≤ 2 ^ 64 := by unfold round8; omega
    have hmapP : g.w32.map BitVec.toNat = g.pv :=
      map_toNat_eq (by rw [hw32l, hpvl, hgi]) (fun j hj => hpre32 j (by omega))
    have hrdP : RdOK (g.lw.getD 4 0#64) (4 * g.w32.length) := RdOK.of_wr (by rw [hw32l]; exact hwP)
    have hcvl : a.a.cvGs.length < 2 ^ 64 := by rw [← h13]; exact BitVec.isLt _
    xrun hk'
    xcallRe hal with (⟨a.rb, g.rt, a.rl⟩ : AllocArgs)
    case room => exact s.regs.rsp.toBitVec.toNat - a.lo.toNat
    case hroom => omega
    case hD => omega
    case hmem =>
      simp only [Reg64s.get64, ibAllocC, callEntry_r14', F7.callEntry_r14]
      rw [hlo', hS']
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => exact hdf
    case hargs => exact hroom
    case hacc =>
      show IbRoomAcc _ _ _
      simp only [callEntry_r14', F7.callEntry_r14]
      rw [hS']; exact hra0.mono hrt hroom.le2
    case hstk =>
      have := (harea.below (n := 160) (by omega)).guard (slack := 0) (by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
      simp only [Reg64s.get64]
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 160 = s.regs.rsp.toBitVec - 8 by rw [htsp]; bv_omega] at this
    case hend =>
      intro ra' a' s' hg hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · exact end_any' hm' (by xent)
    case hret =>
      intro s1 hres
      obtain ⟨hrax, -⟩ := hres
      have hrax' : s1.regs.rax.toBitVec = g.rt := hrax
      refine wpS_sat_pure (by
        conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
        exact entails_refl _) (fun hal1 => ?_)
      simp only [Reg64s.get64, F7.callEntry_r14, callEntry_rdi, callEntry_r14', callEntry_rdi', hn4] at hal1 ⊢
      rw [hlo', hS', alloc_sub g.rt (nF T a) hr8b]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine wpS_sat_ex (entails_refl _) fun ⟨ws, hwsl'⟩ => ?_
      dsimp only
      simp only [st_w32]
      xrun hk'
      have hrl8 := hroom.al_lim
      have hrt8 := hroom.al_top
      have hrtl := hroom.le2
      obtain ⟨hroom8, ht8⟩ := roomOK_alloc hroom (n := round8 (4 * nF T a)) (by unfold round8; omega)
        (by unfold round8; omega)
      xcut (.calls ⟨g.σ, g.x, g.φ, g.rt + BitVec.ofNat 64 (round8 (4 * nF T a)),
        ((g.lw.set 5 g.rt).set 6 0#64).set 7 0#64, g.s, g.fvs, g.ws, g.pv, [], 0, ws, g.t, g.tele, g.xs, g.idx,
        g.iw⟩)
      case pre =>
        refine ⟨⟨htsp, hbx, hbp, h12, h13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB,
            ⟨s0, hs0, hargs, hacc⟩, hal16, by rw [lw3_length]; exact hlwl,
            by rw [lw3_ne _ _ _ _ (by decide) (by decide) (by decide)]; exact hlw0⟩,
          ⟨hrep, hgeo, hka, hext, hφ, hext_pk, by show a.rt.toNat ≤ (g.rt + BitVec.ofNat 64 (round8 (4 * nF T a))).toNat; omega,
            hroom8⟩,
          ⟨hs, hhit, hnohit, hfvl, hwsl, hfvlive, hwslive,
            by show (_ : BitVec 64).toNat = g.s; rw [lw3_ne _ _ _ _ (by decide) (by decide) (by decide)]; exact hlw1⟩,
          by show (_ : BitVec 64).toNat = 0; rw [lw3_7 _ _ _ _ hlwl]; rfl, Nat.zero_le _,
          by show g.pv.length = rP T a; rw [hpvl, hgi], hpvlive,
          by show (_ : BitVec 64).toNat = 0; rw [lw3_6 _ _ _ _ hlwl]; rfl, Nat.le_refl _,
          fun h hh => absurd hh (List.not_mem_nil), hwsl', ?_, fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
        · show P2.InRoom a.rt (g.rt + BitVec.ofNat 64 (round8 (4 * nF T a)))
            ((((g.lw.set 5 g.rt).set 6 0#64).set 7 0#64).getD 5 0#64) (4 * nF T a)
          rw [lw3_5 _ _ _ _ hlwl]
          refine ⟨hrt, ?_⟩
          rw [ht8]; unfold round8; omega
        · show GDone T a (grFromCalls T a g.s g.fvs g.ws g.pv 0 []) g.σ
          have := hdone
          rw [hgi, grFromPV_end] at this
          exact this
      case mem =>
        have hJ' : callsRm T ⟨g.σ, g.x, g.φ, g.rt + BitVec.ofNat 64 (round8 (4 * nF T a)),
            ((g.lw.set 5 g.rt).set 6 0#64).set 7 0#64, g.s, g.fvs, g.ws, g.pv, [], 0, ws, g.t, g.tele, g.xs, g.idx,
            g.iw⟩ ∗ (J ∗ memRegion (g.rt + BitVec.ofNat 64 (4 * nF T a)) (round8 (4 * nF T a) - 4 * nF T a)) ⊢
            memRegion a.rt ((g.rt + BitVec.ofNat 64 (round8 (4 * nF T a))).toNat - a.rt.toNat) := by
          simp only [callsRm]
          rw [lw3_ne _ _ _ _ (by decide) (by decide) (by decide), lw3_ne _ _ _ _ (by decide) (by decide) (by decide),
            lw3_ne _ _ _ _ (by decide) (by decide) (by decide), lw3_5 _ _ _ _ hlwl]
          simp only [pvRm] at hJ
          exact pvd_room hJ (by rw [hpvl, hgi, hw32l]) hwsl' hr8b hrt ht8
        simp only [gMem, gFrameMem, genRuleSig, GRO, GROw]
        rw [← hbx, ← hbp, pure_sepConj_of_true hGall, roomHas_sub, cctRO_sub]
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
        refine sat_ex.2 ⟨⟨_, hJ'⟩, sat_ex.2 ⟨⟨cw, hcw, hrdX, hrdK⟩, ?_⟩⟩
        dsimp only
        simp only [callsRm, st_w32]
        rw [lw3_ne _ _ _ _ (by decide) (by decide) (by decide), lw3_ne _ _ _ _ (by decide) (by decide) (by decide),
          lw3_ne _ _ _ _ (by decide) (by decide) (by decide), lw3_5 _ _ _ _ hlwl, hsOut_sub (g.lw.getD 4 0#64) g.pv]
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
        refine sat_ex.2 ⟨⟨g.w32, hmapP, hrdP⟩, ?_⟩
        dsimp only
        simp only [hrax'] at hm
        xsep hm
      case meas =>
        show callsMeas T a 0 < 2 ^ 100 + rP T a - g.i
        unfold callsMeas
        have := Nat.mul_le_mul (Nat.le_of_lt (by omega : nF T a - 0 < 2 ^ 32 + 1))
          (by omega : a.a.cvGs.length + 2 ≤ 2 ^ 64 + 2)
        omega

end ConLecheX86.F2.Prove.F11.G4.P0bRPv
