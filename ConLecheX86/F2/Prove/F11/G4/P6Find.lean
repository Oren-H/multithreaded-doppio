import ConLecheX86.F2.Prove.F11.G4.P6PB
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P6Model
import ConLecheX86.F2.Prove.F11.G4.P6Read
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenLemmas
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P6.Find
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P6

open ConLecheX86.F2.Prove.F11.G4.P6.PB
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4.P6
open ConLecheX86.F2.Prove.F11.G4.P6.PrefixBinders (code)
open ConLecheX86.Prove.F11.G4T.MajorNfs (wpS_sat_ex wpS_sat_pure roomOK_alloc callEntry_r14' end_any')
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO RdCellsRO RdFits slotArrRO slotCellsRO SlotCellsRO SlotFits)
open ConLecheX86.Prove.F11.Dread (fvarTyP)

variable [XHost] (T : TierI)

omit [XHost] in
/-- A part `J` of the memory dropped. -/
theorem sat_drop {P Q : SepProp} (J : SepProp) {m : Mem 64} (h : P ⊢ Q ∗ J) (hm : m ⊨ P) : m ⊨ Q := by
  have h1 := Satisfies.mono h hm
  have h2 : m ⊨ Q ∗ (J ∗ emp) := by rw [sepConj_emp]; exact h1
  have h3 := Satisfies.drop_mid h2
  rwa [sepConj_emp] at h3

set_option maxHeartbeats 4000000 in
theorem r_find {k : Nat} (hk : XInfixAt code k) (nd nt : Nat) (hnt : nt + 144 ≤ nd)
    (hmt : (mtC T nt).Meets 0 (Kraken.Labels.label! "ib_class_minor_ty"))
    (a : IArgs T PbA) (R : SepProp) (ra : Int64) (t : MachineData) (f : GF T) :
    (cuts T nd a R ra t).Region ((pbC T nd).Outcome 0 a R ra t) (.find f) := by
  xenter hk
  obtain ⟨hL, hs, ⟨ihs, hsl'⟩, hcl, hC32, hsi, h11, hdx, hasl, hasr, h10, hr8, hcx, hjle, hbef⟩ := hpre
  obtain ⟨hC, hbp, h13, hsle, hlen, hlt, hliv, hsd, hrep', hgeo, hka', hext, hφ', hext_pk, htop', hroom'⟩ := id hL
  obtain ⟨hsp, hbx, h12, h14, h15, hdf, hkept, h14t, h15t, ⟨s0, hs0, hargs, hacc⟩, hal, hrl, hroom1, htop1, hpn⟩ :=
    id hC
  obtain ⟨h14a, h15a, ⟨hdi, hlive, hctl, hsz⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, hxa, harea⟩ := id hacc
  have hx : a.a.g.slots[f.g.s] = .minor f.c f.C ihs := by
    rw [List.getElem?_eq_getElem hs] at hsl'; exact Option.some.inj hsl'
  have hW : 1 < Wt := Nat.one_lt_two_pow (by decide)
  have hn64 : (a.a.g.ctors.getD f.c []).length < 2 ^ 64 := h10 ▸ s.regs.r10.toBitVec.isLt
  have hr0 := s.regs.rsp.toBitVec.isLt
  have hneed' : a.lo.toNat + (48 + nd) ≤ s0.regs.rsp.toBitVec.toNat := hneed
  have hsr40 : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have e : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 := by
      rw [hsp]; exact (BitVec.add_sub_cancel _ _).symm
    have ht48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by rw [← hs0]; lia
    rw [e, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia
  have hnN : a.a.g.nP + a.a.g.slots.length < 2 ^ 62 := by
    have h1 := a.rl.isLt
    have h2 := a.rt.isLt
    simp only [nN, round8] at hrl
    lia
  simp only [findMem, loopMem, frameMem]
  by_cases hj : f.j = (a.a.g.ctors.getD f.c []).length
  ·
    xrunH hk
    ·
      have hfn := find_none (a.a.g.ctors.getD f.c []) f.C (fun i hi => hbef i hi (by lia))
      have ht : (@slotTy RState T.I a.a.g f.g.s a.a.g.slots[f.g.s]).run f.g.σ = .ok (Option.none, f.g.σ) := by
        rw [hx, @slotTy_minor RState T.I, hfn]; rfl
      xcut (.none f.g)
      · exact ⟨hC, hsle, hlen, pb_model_none T a hlive hs hsd ht, hrep', hgeo, hka', hext, hφ', hext_pk, htop', hroom'⟩
      · simp only [loopMem, frameMem]
        exact sat_drop ((gCtors a.a.q.gw ↦₆₄ᵣ* f.as) ∗
          CctlRO (f.as.getD f.c 0#64) (a.a.g.ctors.getD f.c [])) (by xent) hm
      · show 0 < (a.a.g.slots.length - f.g.s - 1) * Wt + 3 + ((a.a.g.ctors.getD f.c []).length - f.j)
        lia
    ·
      exfalso
      have hne : (s.regs.rcx.toBitVec == s.regs.r10.toBitVec) = false := by assumption
      exact beq_eq_false_iff_ne.1 hne (BitVec.eq_of_toNat_eq (by rw [hcx, h10, hj]))
  ·
    have hjl : f.j < (a.a.g.ctors.getD f.c []).length := by lia
    have hxj : (a.a.g.ctors.getD f.c []).getD f.j default = (a.a.g.ctors.getD f.c [])[f.j]'hjl :=
      getD_of_lt _ _ hjl
    rw [cctl_focus hjl, show f.as.getD f.c 0#64 + 8#64 + BitVec.ofNat 64 (24 * f.j) = s.regs.r8.toBitVec from
      hr8.symm, cctRO_eq]
    refine wpS_sat_ex (by
      conv =>
        lhs
        simp only [sepExists_sepConj, sepConj_sepExists]
      exact entails_refl _) (fun cw => ?_)
    refine wpS_sat_pure (by
      conv =>
        lhs
        simp only [CctROw, sepConj_assoc, sepConj_pure_left_comm]
      exact entails_refl _) (fun hok => ?_)
    have hcwl : cw.length = 3 := hok.1.len
    have hr8a : RdOK s.regs.r8.toBitVec 24 := hok.2.1
    have hnm : (BitVec.setWidth 32 (cw.getD 0 0#64)).toNat =
        ((a.a.g.ctors.getD f.c []).getD f.j default).cv.name := hok.1.name
    have hnF : ((a.a.g.ctors.getD f.c []).getD f.j default).nF < 2 ^ 32 := by
      have h1 : (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)).toNat =
          ((a.a.g.ctors.getD f.c []).getD f.j default).nF := hok.1.nf
      have h2 := (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)).isLt
      lia
    xrunH hk
    ·
      exfalso
      have he : s.regs.rcx.toBitVec = s.regs.r10.toBitVec := by assumption
      have h1 := congrArg BitVec.toNat he
      rw [hcx, h10] at h1
      lia
    ·
      have hne : ((a.a.g.ctors.getD f.c []).getD f.j default).cv.name ≠ f.C := by
        have he : (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0) ==
            BitVec.setWidth 32 s.regs.r11.toBitVec) = false := by assumption
        rw [beq_eq_false_iff_ne, BitVec.ushiftRight_zero] at he
        intro hEq
        refine he (BitVec.eq_of_toNat_eq ?_)
        rw [hnm, hEq, BitVec.toNat_setWidth, h11]
        lia
      have hne' : ((a.a.g.ctors.getD f.c [])[f.j]'hjl).cv.name ≠ f.C := by rw [← hxj]; exact hne
      have haddr : s.regs.r8.toBitVec + 24#64 = cctAt f.as f.c (f.j + 1) := by
        rw [hr8]
        show f.as.getD f.c 0#64 + 8#64 + BitVec.ofNat 64 (24 * f.j) + 24#64 =
          f.as.getD f.c 0#64 + 8#64 + BitVec.ofNat 64 (24 * (f.j + 1))
        rw [BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        lia
      xcut (.find ⟨f.g, f.as, f.c, f.C, f.j + 1⟩)
      · refine ⟨hL, hs, ⟨ihs, hsl'⟩, hcl, hC32, hsi, h11, hdx, hasl, hasr, h10, haddr, ?_, ?_, ?_⟩
        · show (s.regs.rcx.toBitVec + 1#64).toNat = f.j + 1
          rw [BitVec.toNat_add]
          simp only [BitVec.toNat_ofNat]
          rw [hcx]
          lia
        · show f.j + 1 ≤ (a.a.g.ctors.getD f.c []).length
          lia
        · intro i hl hi
          have hl' : i < (a.a.g.ctors.getD f.c []).length := hl
          have hi' : i < f.j + 1 := hi
          rcases Nat.lt_or_ge i f.j with h1 | h1
          · exact hbef i hl' h1
          · have hif : i = f.j := by lia
            subst hif
            exact hne'
      · simp only [findMem, loopMem, frameMem]
        rw [cctl_focus hjl, show f.as.getD f.c 0#64 + 8#64 + BitVec.ofNat 64 (24 * f.j) =
          s.regs.r8.toBitVec from hr8.symm]
        refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left
          (sepExists_intro (P := fun cw => CctROw s.regs.r8.toBitVec
            ((a.a.g.ctors.getD f.c []).getD f.j default) cw) cw)))) ?_
        simp only [CctROw]
        rw [pure_sepConj_of_true hok]
        xsep hm
      · show (a.a.g.slots.length - f.g.s - 1) * Wt + 3 + ((a.a.g.ctors.getD f.c []).length - (f.j + 1)) <
          (a.a.g.slots.length - f.g.s - 1) * Wt + 3 + ((a.a.g.ctors.getD f.c []).length - f.j)
        lia
    ·
      have hname : ((a.a.g.ctors.getD f.c []).getD f.j default).cv.name = f.C := by
        have he : BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0) =
            BitVec.setWidth 32 s.regs.r11.toBitVec := by assumption
        rw [BitVec.ushiftRight_zero] at he
        have h1 := congrArg BitVec.toNat he
        rw [hnm, BitVec.toNat_setWidth, h11, Nat.mod_eq_of_lt hC32] at h1
        exact h1
      have hfa : (a.a.g.ctors.getD f.c []).find? (·.cv.name == f.C) =
          some ((a.a.g.ctors.getD f.c []).getD f.j default) := by
        rw [hxj]
        exact find_at _ _ _ hjl (fun i hi => hbef i (Nat.lt_trans hi hjl) hi) (by rw [← hxj]; exact hname)
      have hcctl : CctLive f.g.σ.store ((a.a.g.ctors.getD f.c []).getD f.j default) := by
        refine CctLive.ext hext (hctl (a.a.g.ctors.getD f.c []) ?_ _ ?_)
        · rw [getD_of_lt a.a.g.ctors [] hcl]; exact List.getElem_mem hcl
        · rw [hxj]; exact List.getElem_mem hjl
      have hcnt : ((a.a.g.slots.take (f.g.s + 1)).filter isMot).length =
          ((a.a.g.slots.take f.g.s).filter isMot).length := by
        rw [motCount_succ _ _ hs, hx]; simp [isMot]
      have hstk : a.lo.toNat + (144 + nt) + 8 ≤ s.regs.rsp.toBitVec.toNat := by
        rw [hs0] at hneed'; lia
      have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
        have := harea.below (n := 48) (by lia)
        rwa [show s0.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by
          rw [hs0, hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
      xcallI hmt with (⟨a.S, a.B, a.fe, f.g.x, f.g.σ, f.g.φ, a.lo, a.lim, a.rb, f.g.rt, a.rl,
          ⟨a.a.G, a.a.g, a.a.q, f.c, s.regs.r8.toBitVec,
            (a.a.g.ctors.getD f.c []).getD f.j default, a.a.g.nP + f.g.s⟩⟩ :
          IArgs T MtA) (frame := F1)
      case hmem =>
        delta IAt mtSig
        dsimp only
        refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_left (sepConj_mono_right (sepExists_intro
            (P := fun cw => CctROw s.regs.r8.toBitVec
              ((a.a.g.ctors.getD f.c []).getD f.j default) cw) cw))))))
        simp only [CctROw]
        rw [pure_sepConj_of_true hok]
        xent
      case h14 => rw [h14]; exact h14t
      case h15 => rw [h15]; exact h15t
      case hregs =>
        refine ⟨hbx, hsi, rfl, hdx, ?_, P2.GLive.ext hext hlive, hcctl⟩
        show a.a.g.nP + f.g.s + 2 * ((a.a.g.ctors.getD f.c []).getD f.j default).nF < 2 ^ 32
        have hb := hsz f.c f.j
        lia
      case hrep => exact hrep'
      case htop => exact Nat.le_trans hφ' hφ
      case hlo => exact hlim
      case hneed => show a.lo.toNat + (144 + nt) + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hroom => exact hroom'
      case hacc => exact hka'
      case hracc => exact hra.mono (rt' := f.g.rt) (by lia) hroom'.le2
      case hxacc => trivial
      case harea => exact harea'
      case hal =>
        show s.regs.rsp.toBitVec.toNat % 16 = 0
        lia
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14, h14]
        · rw [F7.callEntry_r15, h15]
        · exact end_any' hm' (by xent)
      case hret =>
        intro s1 v σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroomc
        delta IAt mtSig
        dsimp only at hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroomc ⊢
        xrunH hk
        xcut (.ty ⟨⟨f.g.s, σ1, x1, φ1, rt1, f.g.acc⟩, f.g.σ, v⟩)
        · refine ⟨⟨hsp, hbx, h12, h14, h15, by first | rfl | exact hdf, hkept, h14t, h15t,
            ⟨s0, hs0, hargs, hacc⟩, hal, hrl, hroom1, htop1, hpn⟩, hbp, ?_, hs, hlen, hlt,
            fun h hh => (hliv h hh).ext hext1, hsd,
            ⟨.minor f.c f.C ihs, by rw [List.getElem?_eq_getElem hs, hx], ?_⟩, hres1, hrep1,
            ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1, hka1, ConLecheX86.Model.Store.Ext.trans hext hext1, Nat.le_trans hφ1 hφ', (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk),
            Nat.le_trans htop' hrt1, hroomc⟩
          · show s.regs.r13.toBitVec.toNat = ((a.a.g.slots.take (f.g.s + 1)).filter isMot).length
            rw [hcnt]; exact h13
          · rw [@slotTy_minor RState T.I, hfa]; exact hM1
        · simp only [loopMem, frameMem]
          rw [← junk_join htop' hrt1]
          exact sat_drop (CctRO s.regs.r8.toBitVec ((a.a.g.ctors.getD f.c []).getD f.j default) ∗
            ((gCtors a.a.q.gw ↦₆₄ᵣ* f.as) ∗
              cctlHole (f.as.getD f.c 0#64) (a.a.g.ctors.getD f.c []) f.j)) (by xent) hm
        · show (a.a.g.slots.length - f.g.s - 1) * Wt + 1 <
            (a.a.g.slots.length - f.g.s - 1) * Wt + 3 + ((a.a.g.ctors.getD f.c []).length - f.j)
          lia

end ConLecheX86.F2.Prove.F11.G4.P6.Find
