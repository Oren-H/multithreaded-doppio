import ConLecheX86.F2.Prove.F11.G4.P0bRRofTail
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bCLFacts
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bCuts
import ConLecheX86.F2.Prove.F11.G4.P0bGFacts
import ConLecheX86.F2.Prove.F11.G4.P0bRofLend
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
import ConLecheX86.F2.Prove.F11.TierLend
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
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.Store.WordRd
import ConLecheX86.F2.Prove.Store.RoRd

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P0bRRof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4

open ConLecheX86.Prove.F11.G4.P0b
open ConLecheX86.Prove.F11.G4.P0b
open ConLecheX86.F2.Prove.F11.G4.P0b ConLecheX86.F2.Prove.F11.G4.P0bCuts
open ConLecheX86.Prove.F11.G4.P0bCuts hiding clCode clM clR gSlots grM nF rP
open ConLecheX86.Prove.F11.G4.P0bCuts hiding clCode clM clR gSlots grM nF rP
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4
open ConLecheX86.F2.Prove.F11.G4.P0bCode (code)

private theorem anLen_of {L r d : Nat} (hd : d = 0) (h : r = L) : L = r - d := by omega

set_option linter.unusedSectionVars false

variable [XHost] (T : TierI)

omit [XHost] in
/-- The low half of a word after a 32-bit store at byte 0 is the stored value. -/
theorem lo32_putW_toNat (x : BitVec 64) (v : BitVec 32) : (BitVec.setWidth 32 (putW x 0 .W32 v)).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth, toNat_putW x 0 .W32 v (by decide)]
  have hv : v.toNat < 2 ^ 32 := v.isLt
  show (x.toNat % 2 ^ (8 * 0) + v.toNat * 2 ^ (8 * 0) + x.toNat / 2 ^ (8 * (0 + 4)) * 2 ^ (8 * (0 + 4))) % 2 ^ 32 =
    v.toNat
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.mod_one, Nat.mul_one, Nat.zero_add]
  omega

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem gr_rof {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (han : (mkAppNK T nd).Meets 0 (Kraken.Labels.label! "mk_app_n"))
    (hct : (mkConstK T nd).Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (hap : (mkAppK T.V nd).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hbd : (ConLecheX86.F2.Prove.F11.G4.P1.bindC T).Meets 0 (Kraken.Labels.label! "ib_gen_binders"))
    (hcl : (closeLamsC T nd).Meets 0 (Kraken.Labels.label! "ib_close_lams"))
    (a : IArgs T GrA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GG T) (r : Nat) :
    (gcuts T nd a R ra t).Region ((genRuleC T nd).Outcome 0 a R ra t) (.rof g r) := by
  have hk := gCode_of hk
  xenter hk
  have hpre0 : RofRegs T nd a t s g r := hpre
  obtain ⟨⟨htsp, hrbx, hrbp, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hlwl, hlw0⟩,
    ⟨hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, ⟨hs, hhit, hnohit, hfl, hwl, hfvlive, hwslive, hlw1⟩, hlw7, hi, hpvl,
    hpvlive, hlw6, hihl, hihlive, hw32l, hHin, hw32, hkind, hlw13, hlw12, hxsl, hxslive, hidxlive, hiok, hIin, hrcx,
    hrdx, hr, hrax, hnot, hdone⟩ := hpre
  obtain ⟨-, -, ⟨hdi, hsi, hdx, hcx, hr8, hr9, hnrc, hcv, hlvls, hglive, hcct, hnames⟩, hrep0, hφt, hlim, hneed,
    hroom0⟩ := id hargs
  obtain ⟨hka0, hra0, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hf : GOK a.a.g a.a.q.gw ∧ RdOK a.a.G 64 ∧ a.a.q.rd.slots = a.a.g.slots ∧
      G4T.MinorSlot.RdFits a.a.q.rd a.a.q.Ps ∧ RdOK (gRD a.a.q.gw) 24 ∧
      RdOK a.a.q.SA (24 * a.a.q.rd.slots.length) := by
    simp only [gMem, genRuleSig, GRO, GROw] at hmem
    simp only [sepConj_assoc, sepConj_pure_left_comm] at hmem
    exact (sat_pure_sepConj.1 hmem).1
  simp only [gMem, gFrameMem, rofRm, callsRm, genRuleSig, GRO, GROw, CctRO]
  rw [pure_sepConj_of_true hf, sepExists_pure_eq, hsRO_sub a.a.namesA, hsRO_sub a.a.q.RC, roomHas_sub,
    hsOut_sub (g.lw.getD 2 0#64), hsOut_sub (g.lw.getD 4 0#64), hsOut_sub (ihpXs g.iw), hsOut_sub (ihpIdx g.iw)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine wpS_sat_ex (entails_refl _) fun ⟨J, hJ⟩ => wpS_sat_ex (entails_refl _) fun ⟨vsI, hvI, hrdI⟩ =>
    wpS_sat_ex (entails_refl _) fun ⟨vsX, hvX, hrdX⟩ => wpS_sat_ex (entails_refl _) fun ⟨vsP, hvP, hrdP⟩ =>
    wpS_sat_ex (entails_refl _) fun ⟨vsF, hvF, hrdF⟩ => wpS_sat_ex (entails_refl _) fun ⟨cw, hcw, hrdC, hrdK⟩ =>
    wpS_sat_ex (entails_refl _) fun ⟨vsR, hvR, hrdR⟩ => wpS_sat_ex (entails_refl _) fun ⟨vsN, hvN, hrdN⟩ => ?_
  dsimp only
  have hJ0 : ((P1.HsOut (g.lw.getD 2 0#64) g.fvs ∗ P1.HsOut (g.lw.getD 3 0#64) g.ws ∗
      P1.HsOut (g.lw.getD 4 0#64) g.pv ∗ ConLecheX86.Prove.Store.pointsToWords32 (g.lw.getD 5 0#64) g.w32) ∗
      (g.lw.getD 8 0#64 ↦₆₄* g.iw) ∗ P1.HsOut (ihpXs g.iw) g.xs ∗ P1.HsOut (ihpIdx g.iw) g.idx) ∗ J ⊢
      memRegion a.rt (g.rt.toNat - a.rt.toNat) := by
    rw [hsOut_sub (g.lw.getD 2 0#64), hsOut_sub (g.lw.getD 4 0#64), hsOut_sub (ihpXs g.iw),
      hsOut_sub (ihpIdx g.iw)]
    exact hJ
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
  have hvRl : vsR.length = a.a.q.rd.recCls.length := by rw [← hvR, List.length_map]
  have hvNl : vsN.length = a.a.cvGs.length := by simpa using congrArg List.length hvN
  rw [show ConLecheX86.Prove.F9.pointsToWords32RO a.a.q.RC vsR =
      ConLecheX86.Prove.F9.pointsToWords32RO s.regs.rdx.toBitVec vsR by rw [hrdx],
    show ConLecheX86.Prove.F9.pointsToWords32RO a.a.namesA vsN =
      ConLecheX86.Prove.F9.pointsToWords32RO s.regs.r12.toBitVec vsN by rw [hr12]]
  have hrdR' : RdOK s.regs.rdx.toBitVec (4 * vsR.length) := hrdx ▸ hrdR
  have hrdN' : RdOK s.regs.r12.toBitVec (4 * vsN.length) := hr12 ▸ hrdN
  xstep 3
  case h.hf =>
    rename_i hne
    have hne' : s.regs.rcx.toBitVec ≠ s.regs.r13.toBitVec := by simpa using hne
    have hrn : r < a.a.cvGs.length := by
      rcases Nat.lt_or_ge r a.a.cvGs.length with h | h
      · exact h
      · exfalso; apply hne'; apply BitVec.eq_of_toNat_eq; omega
    have hbR : s.regs.rcx.toBitVec.toNat < vsR.length := by omega
    refine FixRun.wpS_rdU (RoRd.ro_u32_0 (a := s.regs.rdx.toBitVec) (idx := s.regs.rcx.toBitVec) (vs := vsR) (by xent) hbR)
      fun hRd => ?_
    have hRa : RdOK (s.regs.rdx.toBitVec + s.regs.rcx.toBitVec * 4#64) 4 := WordRd.acc_unitR0 hrdR' (by omega)
    xstep 2
    clear hRd hRa
    rotate_left
    · xrun hk
      rename_i hne2
      rw [hrcx] at hne2
      have hneq : a.a.q.rd.recCls.getD r 0 ≠ g.t := by
        intro hc
        apply (beq_eq_false_iff_ne.1 hne2)
        apply BitVec.eq_of_toNat_eq
        rw [getD_toNat hvR r (by omega), hc, hrax]
      xcut (.rof g (r + 1))
      case pre =>
        refine ⟨⟨htsp, hrbx, hrbp, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hlwl, hlw0⟩,
          ⟨hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, ⟨hs, hhit, hnohit, hfl, hwl, hfvlive, hwslive, hlw1⟩, hlw7, hi,
          hpvl, hpvlive, hlw6, hihl, hihlive, hw32l, hHin, hw32, hkind, hlw13, hlw12, hxsl, hxslive, hidxlive, hiok,
          hIin, ?_, hrdx, by omega, hrax, ?_, hdone⟩
        · show (s.regs.rcx.toBitVec + 1#64).toNat = r + 1
          rw [BitVec.toNat_add, hrcx]; simp only [BitVec.toNat_ofNat]; omega
        · intro r' hr'
          rcases Nat.lt_or_ge r' r with h | h
          · exact hnot r' h
          · rw [show r' = r by omega]; exact hneq
      case mem =>
        rw [← hsOut_eq_of hvF hrdF, ← hsOut_eq_of hvP hrdP, ← hsOut_eq_of hvX hrdX, ← hsOut_eq_of hvI hrdI,
          ← hsRO_eq_of hvN hrdN', ← hsRO_eq_of hvR hrdR', hr12, hrdx] at hm
        simp only [gMem, gFrameMem, rofRm, callsRm, genRuleSig, GRO, GROw, CctRO]
        rw [pure_sepConj_of_true hf, sepExists_pure_eq, roomHas_sub]
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
        refine rsat_ex.2 ⟨⟨J, hJ0⟩, rsat_ex.2 ⟨⟨cw, hcw, hrdC, hrdK⟩, ?_⟩⟩
        dsimp only
        xsep hm
      case meas => omega
    ·
      rename_i heq
      rw [hrcx] at heq
      have hrecr : a.a.q.rd.recCls.getD r 0 = g.t := by
        rw [← getD_toNat hvR r (by omega), heq]; exact hrax
      have hvFl : vsF.length = nF T a := by rw [← hfl, ← hvF, List.length_map]
      have hb7 : (g.lw.getD 7 0#64).toNat < vsF.length := by omega
      have hiwl : g.iw.length = 3 := hiok.len
      have hrdIW : RdOK (g.lw.getD 8 0#64) 24 := by
        refine RdOK.within_wr hra0.2.2.2 ?_
        have := hIin.1; have := hIin.2; have := hroom.le2
        have := (g.lw.getD 8 0#64).isLt
        simp only [BitVec.toNat_sub]; omega
      have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
      have harea8 : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
        have := harea.below (n := 160) (by omega)
        rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 160 = s.regs.rsp.toBitVec - 8#64 by
          rw [htsp]; bv_omega] at this
      have hgi : g.i < g.fvs.length := by omega
      have hf_i : (BitVec.setWidth 64 (vsF.getD (g.lw.getD 7 0#64).toNat 0#32)).toNat = g.fvs.getD g.i 0 := by
        rw [BitVec.toNat_setWidth, hlw7, getD_toNat hvF g.i (by omega)]
        have := (vsF.getD g.i 0#32).isLt
        rw [← getD_toNat hvF g.i (by omega)]; omega
      have hrl32 : a.a.rlvls < 2 ^ 32 := rlt32_of_decodeLs hrep0.1.wf hlvls
      have hcvm : a.a.cvGs.getD r default ∈ a.a.cvGs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrn]; exact List.getElem_mem hrn
      have hnm : ∀ j, j = r → (BitVec.setWidth 64 (vsN.getD j 0#32)).toNat = (a.a.cvGs.getD r default).name := by
        intro j hj; rw [hj, rtn64_32]; exact name_at hvN hrn
      have hbN : s.regs.rcx.toBitVec.toNat < vsN.length := by omega
      have hgwl : a.a.q.gw.length = 8 := hf.1.len
      have hcwl : cw.length = 3 := hcw.len
      have hnp : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 6 0#64 >>> 32))).toNat = rP T a := by
        rw [rtn64_32]; exact hf.1.npre
      have hnf : (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))).toNat = nF T a := by
        rw [rtn64_32]; exact hcw.nf
      have hrP32 : rP T a < 2 ^ 32 := by
        have h1 := (BitVec.setWidth 32 (a.a.q.gw.getD 6 0#64 >>> 32)).isLt
        rw [rtn64_32] at hnp; omega
      have hnF32 : nF T a < 2 ^ 32 := by
        have h1 := (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)).isLt
        rw [rtn64_32] at hnf; omega
      have htele : g.tele < 2 ^ 32 := by
        have hl : g.i < a.a.x.kinds.length := by rw [hcw.nkinds]; exact hi
        have hkm : a.a.x.kinds.getD g.i .ordinary ∈ a.a.x.kinds := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
        have := hcw.kinds _ hkm
        simp only [hkind] at this
        exact this.2
      have hjA : (g.lw.getD 6 0#64).toNat < g.w32.length := by omega
      have hwrH : WrOK (g.lw.getD 5 0#64) (4 * nF T a) := by
        refine WrOK.within hra0.2.2.2 ?_
        have := hHin.1; have := hHin.2; have := hroom.le2
        have := (g.lw.getD 5 0#64).isLt
        simp only [BitVec.toNat_sub]; omega
      have hrdG : RdOK s.regs.rbx.toBitVec 64 := hrbx ▸ hf.2.1
      have hrdXc : RdOK s.regs.rbp.toBitVec 24 := hrbp ▸ hrdC
      have hφ0 : g.φ ≤ fuelTop := Nat.le_trans hφ hφt
      xrun hk
      xcallKL2 T.cells_noRO han with
        (@ConLecheX86.F2.Prove.F7.KArgs.mk T.V AnA a.S a.B a.fe g.x g.σ g.φ false a.lo a.lim ⟨g.fvs.getD g.i 0, ihpXs g.iw, 0, g.xs⟩)
        (X86WP.Heap.pointsToWords32 (ihpXs g.iw) vsX) (ConLecheX86.Prove.F9.pointsToWords32RO (ihpXs g.iw) vsX) emp
        (frame := F1)
      case hl => exact RofLend.lends_w32 _ _
      case hx =>
        show _ ⊢ HsRO (ihpXs g.iw + BitVec.ofNat 64 (4 * 0)) g.xs
        rw [show ihpXs g.iw + BitVec.ofNat 64 (4 * 0) = ihpXs g.iw by simp]
        exact RofLend.hsRO_of_words hvX hrdX
      case hdup => rw [sepConj_emp]; exact entails_refl _
      case hmem =>
        simp only [ConLecheX86.F2.Prove.F7.KAt]
        xent
      case h14 => exact (congrArg (·.toBitVec) h14).trans hS
      case h15 => exact (congrArg (·.toBitVec) h15).trans hB
      case hregs =>
        refine ⟨hf_i, rfl, rfl, ?_, hfvlive _ (getD_mem hgi), hxslive⟩
        refine anLen_of (by first | rfl | simp) ?_
        show (g.lw.getD 12 0#64).toNat = g.xs.length
        omega
      case hrep => exact hrep
      case hn => exact hφ0
      case htop => exact hφ0
      case hlo => exact hlim
      case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
      case hacc => exact hka
      case hxacc => trivial
      case harea => exact harea8
      case hal => exact hal0
      case hdf => exact hdf
      case hend => exact gr_end T nd a R ra t _ h14 h15 hkept (by xent)
      case hret =>
        intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
        simp only [ConLecheX86.F2.Prove.F7.KAt]
        obtain ⟨hrax1, hlv1⟩ := hres1
        have hrax1' : s1.regs.rax.toBitVec.toNat = v1 := hrax1
        have hv1 : v1 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hlv1
        have hxa1 : a.σ.store.Ext σ1.store := hext.trans hext1
        have hxa1_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)
        have hxg1 : g.σ.store.Ext σ1.store := hext1
        have hxg1_pk := hext1_pk
        have hg1 : KGeom T.V g.x x1 := hgeo1
        have hφa1 : φ1 ≤ a.φ := Nat.le_trans hφ1 hφ
        have hM := And.intro hm1 True.intro
        clear hm1
        xstep 2
        rw [if_pos (show 10 < g.lw.length by omega)]
        refine FixRun.wpS_rdU (RoRd.ro_u32_0 (a := s.regs.r12.toBitVec) (idx := s.regs.rcx.toBitVec) (vs := vsN) (by xent) hbN)
          fun hNd => ?_
        have hNa : RdOK (s.regs.r12.toBitVec + s.regs.rcx.toBitVec * 4#64) 4 := WordRd.acc_unitR0 hrdN' (by omega)
        xrun hk
        clear hNd hNa
        xcallK hct with (@ConLecheX86.F2.Prove.F7.KArgs.mk T.V NuArgs a.S a.B a.fe x1 σ1 φ1 false a.lo a.lim
            ⟨(a.a.cvGs.getD r default).name, a.a.rlvls⟩) (frame := F2)
        case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt]; xent
        case h14 => exact (congrArg (·.toBitVec) h14).trans hS
        case h15 => exact (congrArg (·.toBitVec) h15).trans hB
        case hregs =>
          refine ⟨?_, ?_, P2.isSome_decodeN_ext hxa1 (hnames _ hcvm), P2.isSome_decodeLs_ext hxa1 hlvls⟩
          · exact hnm _ hrcx
          · have e : (BitVec.setWidth 64 (BitVec.setWidth 32 (g.lw.getD 0 0#64))).toNat = a.a.rlvls := by
              rw [rtn64_32, BitVec.toNat_setWidth, hlw0]; exact Nat.mod_eq_of_lt hrl32
            exact e
        case hrep => exact hrep1
        case hn => exact Nat.le_trans hφa1 hφt
        case htop => exact Nat.le_trans hφa1 hφt
        case hlo => exact hlim
        case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
        case hacc => exact ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hg1
        case hxacc => trivial
        case harea => exact harea8
        case hal => exact hal0
        case hdf => first | rfl | exact hdf
        case hend => exact gr_end T nd a R ra t _ h14 h15 hkept (by xent)
        case hret =>
          intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
          simp only [ConLecheX86.F2.Prove.F7.KAt]
          obtain ⟨hrax2, hlv2⟩ := hres2
          have hrax2' : s2.regs.rax.toBitVec.toNat = v2 := hrax2
          have hv2 : v2 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep2.1.wf2 hlv2
          have hxa2 : a.σ.store.Ext σ2.store := hxa1.trans hext2
          have hxa2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hxa1 hext2 hxa1_pk hext2_pk)
          have hxg2 : g.σ.store.Ext σ2.store := hxg1.trans hext2
          have hxg2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hxg1 hext2 hxg1_pk hext2_pk)
          have hg2 : KGeom T.V g.x x2 := hg1.trans hgeo2
          have hφa2 : φ2 ≤ a.φ := Nat.le_trans hφ2 hφa1
          have hM := And.intro hm2 hM
          clear hm2
          first | rw [← hrbx] | skip
          xstep 3
          refine FixRun.wpS_rdU (RoRd.ro_hi (a := s.regs.rbx.toBitVec) (ea := s.regs.rbx.toBitVec + 52#64) (ws := a.a.q.gw) (i := 6)
            (by xent) (RoRd.off_eq _ rfl (by decide)) (by omega)) fun hGd => ?_
          have hGa : RdOK (s.regs.rbx.toBitVec + 52#64) 4 :=
            RdOK.within hrdG (by rw [RoRd.off_eq (n := 52) _ rfl (by decide)]; decide)
          xrun hk
          clear hGd hGa
          xcallKL2 T.cells_noRO han with
            (@ConLecheX86.F2.Prove.F7.KArgs.mk T.V AnA a.S a.B a.fe x2 σ2 φ2 false a.lo a.lim ⟨v2, g.lw.getD 4 0#64, 0, g.pv⟩)
            (X86WP.Heap.pointsToWords32 (g.lw.getD 4 0#64) vsP)
            (ConLecheX86.Prove.F9.pointsToWords32RO (g.lw.getD 4 0#64) vsP) emp (frame := F3)
          case hl => exact RofLend.lends_w32 _ _
          case hx =>
            show _ ⊢ HsRO (g.lw.getD 4 0#64 + BitVec.ofNat 64 (4 * 0)) g.pv
            rw [show g.lw.getD 4 0#64 + BitVec.ofNat 64 (4 * 0) = g.lw.getD 4 0#64 by simp]
            exact RofLend.hsRO_of_words hvP hrdP
          case hdup => rw [sepConj_emp]; exact entails_refl _
          case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt]; xent
          case h14 => exact (congrArg (·.toBitVec) h14).trans hS
          case h15 => exact (congrArg (·.toBitVec) h15).trans hB
          case hregs =>
            refine ⟨?_, rfl, rfl, ?_, hlv2, fun h hh => LiveE.ext hxg2 (hpvlive h hh)⟩
            · exact tn_eax hrax2' hv2
            · refine anLen_of (by first | rfl | simp) ?_
              show (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 6 0#64 >>> 32))).toNat = g.pv.length; omega
          case hrep => exact hrep2
          case hn => exact Nat.le_trans hφa2 hφt
          case htop => exact Nat.le_trans hφa2 hφt
          case hlo => exact hlim
          case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
          case hacc => exact ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hg2
          case hxacc => trivial
          case harea => exact harea8
          case hal => exact hal0
          case hdf => first | rfl | exact hdf
          case hend => exact gr_end T nd a R ra t _ h14 h15 hkept (by xent)
          case hret =>
            intro s3 v3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
            simp only [ConLecheX86.F2.Prove.F7.KAt]
            obtain ⟨hrax3, hlv3⟩ := hres3
            have hrax3' : s3.regs.rax.toBitVec.toNat = v3 := hrax3
            have hv3 : v3 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep3.1.wf2 hlv3
            have hxa3 : a.σ.store.Ext σ3.store := hxa2.trans hext3
            have hxa3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hxa2 hext3 hxa2_pk hext3_pk)
            have hxg3 : g.σ.store.Ext σ3.store := hxg2.trans hext3
            have hxg3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hxg2 hext3 hxg2_pk hext3_pk)
            have hg3 : KGeom T.V g.x x3 := hg2.trans hgeo3
            have hφa3 : φ3 ≤ a.φ := Nat.le_trans hφ3 hφa2
            have hM := And.intro hm3 hM
            clear hm3
            xrun hk
            xcallKL2 T.cells_noRO han with
              (@ConLecheX86.F2.Prove.F7.KArgs.mk T.V AnA a.S a.B a.fe x3 σ3 φ3 false a.lo a.lim ⟨v3, ihpIdx g.iw, 0, g.idx⟩)
              (X86WP.Heap.pointsToWords32 (ihpIdx g.iw) vsI)
              (ConLecheX86.Prove.F9.pointsToWords32RO (ihpIdx g.iw) vsI) emp (frame := F4)
            case hl => exact RofLend.lends_w32 _ _
            case hx =>
              show _ ⊢ HsRO (ihpIdx g.iw + BitVec.ofNat 64 (4 * 0)) g.idx
              rw [show ihpIdx g.iw + BitVec.ofNat 64 (4 * 0) = ihpIdx g.iw by simp]
              exact RofLend.hsRO_of_words hvI hrdI
            case hdup => rw [sepConj_emp]; exact entails_refl _
            case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt]; xent
            case h14 => exact (congrArg (·.toBitVec) h14).trans hS
            case h15 => exact (congrArg (·.toBitVec) h15).trans hB
            case hregs =>
              refine ⟨?_, rfl, rfl, ?_, hlv3, fun h hh => LiveE.ext hxg3 (hidxlive h hh)⟩
              · exact tn_eax hrax3' hv3
              · refine anLen_of (by first | rfl | simp) ?_
                show (g.iw.getD 2 0#64).toNat = g.idx.length; have := hiok.nidx; omega
            case hrep => exact hrep3
            case hn => exact Nat.le_trans hφa3 hφt
            case htop => exact Nat.le_trans hφa3 hφt
            case hlo => exact hlim
            case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
            case hacc => exact ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hg3
            case hxacc => trivial
            case harea => exact harea8
            case hal => exact hal0
            case hdf => first | rfl | exact hdf
            case hend => exact gr_end T nd a R ra t _ h14 h15 hkept (by xent)
            case hret =>
              intro s4 v4 σ4 x4 φ4 hm4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
              simp only [ConLecheX86.F2.Prove.F7.KAt]
              obtain ⟨hrax4, hlv4⟩ := hres4
              have hrax4' : s4.regs.rax.toBitVec.toNat = v4 := hrax4
              have hv4 : v4 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep4.1.wf2 hlv4
              have hxa4 : a.σ.store.Ext σ4.store := hxa3.trans hext4
              have hxa4_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hxa3 hext4 hxa3_pk hext4_pk)
              have hxg4 : g.σ.store.Ext σ4.store := hxg3.trans hext4
              have hxg4_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hxg3 hext4 hxg3_pk hext4_pk)
              have hx14 : σ1.store.Ext σ4.store := (hext2.trans hext3).trans hext4
              have hx14_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans (hext2.trans hext3) hext4 (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 hext3 hext2_pk hext3_pk) hext4_pk)
              have hg4 : KGeom T.V g.x x4 := hg3.trans hgeo4
              have hφa4 : φ4 ≤ a.φ := Nat.le_trans hφ4 hφa3
              obtain ⟨hm4, hm3, hm2, hm1, -⟩ := And.intro hm4 hM
              refine wpS_sat_imp (rof_tail T hk nd hap hbd hcl a R ra t g r s hpre0 hrn hrecr _ ?lw4 ?hfr ?hsp ?hlw4
                ?hlw10 ?hlw9 ?hrax x4 φ4 hm1 hm2 hm3 hm4 hrep4 hg4 hxg4 hx14 hxg4_pk hφa4 hlv1 hlv4) ?hmem
              case lw4 =>
                exact (g.lw.set 10 s.regs.rcx.toBitVec).set 9
                  (putW (g.lw.getD 9 0#64) 0 Width.W32 (BitVec.setWidth 32 s1.regs.rax.toBitVec))
              case hrax => exact hrax4'
              case hsp => rfl
              case hfr =>
                refine ⟨htsp, hrbx, hrbp, hr12, hr13, h14, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal,
                 ?_, ?_⟩
                · simp only [List.length_set]; exact hlwl
                · rw [getD_set_ne64 _ 9 0 _ _ (by omega), getD_set_ne64 _ 10 0 _ _ (by omega)]; exact hlw0
              case hlw4 =>
                intro j h9 h10
                rw [getD_set_ne64 _ 9 j _ _ (Ne.symm h9), getD_set_ne64 _ 10 j _ _ (Ne.symm h10)]
              case hlw10 =>
                rw [getD_set_ne64 _ 9 10 _ _ (by omega), getD_set64_ite, if_pos rfl,
                 if_pos (show 10 < g.lw.length by omega)]; exact hrcx
              case hlw9 =>
                rw [getD_set64_ite, if_pos rfl, if_pos (show 9 < (g.lw.set 10 s.regs.rcx.toBitVec).length by
                 rw [List.length_set]; omega), lo32_putW_toNat, BitVec.toNat_setWidth, hrax1']
                exact Nat.mod_eq_of_lt hv1
              case hmem =>
                intro m hm
                rw [← hsOut_eq_of hvF hrdF, ← hsOut_eq_of hvP hrdP, ← hsOut_eq_of hvX hrdX, ← hsOut_eq_of hvI hrdI,
                  ← hsRO_eq_of hvN hrdN', ← hsRO_eq_of hvR hrdR', hr12, hrdx] at hm
                try rw [hrbx] at hm
                simp only [gMem, gFrameMem, rofRm, callsRm, genRuleSig, GRO, GROw, CctRO]
                rw [pure_sepConj_of_true hf, sepExists_pure_eq, roomHas_sub]
                simp only [sepExists_sepConj_left, sepExists_sepConj_right]
                refine rsat_ex.2 ⟨⟨J, hJ0⟩, rsat_ex.2 ⟨⟨cw, hcw, hrdC, hrdK⟩, ?_⟩⟩
                dsimp only
                xsep hm
  next =>
    xrun hk
    have hrn' : r = a.a.cvGs.length := by
      have h1 : s.regs.rcx.toBitVec = s.regs.r13.toBitVec := by
        first
          | simpa using ‹(s.regs.rcx.toBitVec == s.regs.r13.toBitVec) = true›
          | (rename_i h _; simpa using h)
          | (rename_i h _ _; simpa using h)
      have := congrArg BitVec.toNat h1
      omega
    have hcn : classRecOf a.a.q.rd.recCls a.a.cvGs g.t = none := classRecOf_none (fun r' hr' => hnot r' (by omega))
    have hmod : grM T a a.σ = .ok (none, g.σ) := hdone none g.σ (by rw [hcn]; rfl)
    have hxc := rxc_fold T nd a cw hf ⟨hcw, hrdC, hrdK⟩
    xend
    refine rret_none T nd a R ra t s _ g.lw t.regs.rbx.toBitVec t.regs.rbp.toBitVec t.regs.r12.toBitVec
      t.regs.r13.toBitVec g.σ g.x g.φ g.rt htsp (by omega) hlwl ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept rfl
      ⟨hmod, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ ?_
    · rfl
    · rw [← hsOut_eq_of hvF hrdF, ← hsOut_eq_of hvP hrdP, ← hsOut_eq_of hvX hrdX, ← hsOut_eq_of hvI hrdI,
        ← hsRO_eq_of hvN hrdN', ← hsRO_eq_of hvR hrdR', hr12, hrdx] at hm
      have hm2 := sat_swap hm (by xent) hJ0
      have hm3 := sat_swap hm2 (by xent) hxc
      xsep hm3

end ConLecheX86.F2.Prove.F11.G4.P0bRRof
