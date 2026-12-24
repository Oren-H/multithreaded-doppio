import ConLecheX86.F2.Prove.F11.Iota.PartsAtDdLemmas
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Lemmas
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.PartsAtCode
import ConLecheX86.F2.Prove.F11.Iota.PartsAtForms
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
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
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.PA
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.PA

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Leaf (u32s)
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink)
open ConLecheX86.F2.Prove.F11.Iota.IotaPartsAtB (code)

variable [XHost] (T : TierI) (L : EnvLink T.V)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem r_dd {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 104 ≤ nd) (a : IArgs T PA)
    (hpos : 0 < a.rt.toNat) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (lvls : Handle)
    (params pd fd args : List Handle) :
    (cuts T L nd a R ra t).Region ((iotaPartsAtLL T L nd).Outcome 0 a R ra t) (.dd g lvls params pd fd args) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrep, hgeo, henv,
    hka, hext, hφ, hext_pk, hq1, hq2, hroom, hwl, hcnP, hmI, hrP, hnF⟩, hw0, hw1, hw4, hw5, hw6, hw7, hw8, hpdl, hfdl, hargl,
    hrax, hrdx, hrun, hlv32, hhp, hhpd, hhfd, hhar⟩ := hpre
  obtain ⟨⟨-, -, -, -, -, -, hneed, hroom0⟩, -⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs104 : s.regs.rsp.toBitVec.toNat + 104 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 104) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hts : t.regs.rsp.toBitVec - 104#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 104) (by lia)
  rw [hts] at hsr hsw
  have hrl : a.rt.toNat + 72 ≤ a.rl.toNat := by have := hroom.le2; lia
  have hw16 := rec_wr hra hrbx hrl 16 (by lia)
  have hw24 := rec_wr hra hrbx hrl 24 (by lia)
  have hr48 := rec_rd hra hrbx hrl 48 (by lia)
  have hgrt := g.rt.isLt
  have p1 := dd_round8_ge (4 * params.length); have p2 := dd_round8_mod (4 * params.length)
  have d1 := dd_round8_ge (4 * pd.length); have d2 := dd_round8_mod (4 * pd.length)
  have f1 := dd_round8_ge (4 * fd.length); have f2 := dd_round8_mod (4 * fd.length)
  have a1 := dd_round8_ge (4 * args.length); have a2 := dd_round8_mod (4 * args.length)
  have hgal := hroom.al_top
  have hr8 : a.rt.toNat % 8 = 0 := hroom0.al_top
  have toN : ∀ (x : BitVec 64) (n : Nat), x.toNat + n < 2 ^ 64 → (x + BitVec.ofNat 64 n).toNat = x.toNat + n := by
    intro x n h; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  delta FrameA FrameB RoomU DdL
  rw [words9 hrbx.symm hwl, RecC]
  simp only [sepConj_assoc, sepConj_pure_left_comm]
  refine wpS_pure_front' ?_
  intro hrt
  have hq8 : g.q.toNat % 8 = 0 := by lia
  have hPD : (qPD T g params).toNat = g.q.toNat + round8 (4 * params.length) := toN _ _ (by lia)
  have hFD : (qFD T g params pd).toNat = (qPD T g params).toNat + round8 (4 * pd.length) := toN _ _ (by lia)
  have hA : (qA T g params pd fd).toNat = (qFD T g params pd).toNat + round8 (4 * fd.length) := toN _ _ (by lia)
  have hrt' : g.rt.toNat = (qA T g params pd fd).toNat + round8 (4 * args.length) := by lia
  have hpl : (BitVec.ofNat 64 params.length).toNat = params.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by lia)
  have hcl : (BitVec.ofNat 64 (aCnP T a)).toNat = aCnP T a := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by lia)
  have hmil : (BitVec.ofNat 64 (aMI T a)).toNat = aMI T a := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by lia)
  have hrpl : (BitVec.ofNat 64 (aRP T a)).toNat = aRP T a := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by lia)
  have hnone : ¬ (params.length = aCnP T a ∧ aRP T a ≤ aMI T a ∧
      (args.drop (aCnP T a)).length = aMI T a - aRP T a) →
      @iotaPartsAtF2 RState T.I a.a.cij.cv (aCnP T a) (aMI T a) (aRP T a) a.a.rl a.σ = .ok (none, g.σ) := by
    intro hn; rw [hrun, if_neg hn]
  xrun hk
  ·
    rename_i hc1
    have hne : ¬ params.length = aCnP T a := by
      intro he
      rw [hw6, he] at hc1
      simp at hc1
    xcut (.none g)
    · exact ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩,
        hal, hrep, hgeo, henv, hka, hext, hφ, hext_pk, hq1, hq2, hroom, hwl, hcnP, hmI, hrP, hnF⟩,
        hnone (fun h => hne h.1)⟩
    · delta FrameA FrameB
      rw [hrbx] at hm
      have hm' := Satisfies.mono (dd_none_room hq1 hPD hFD hA hrt') hm
      xsep hm'
  ·
    rename_i hc1 hc2
    have hne : ¬ aRP T a ≤ aMI T a := by
      intro he
      simp only [BitVec.ult, hmil, hrpl, decide_eq_true_eq] at hc2
      lia
    xcut (.none g)
    · exact ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩,
        hal, hrep, hgeo, henv, hka, hext, hφ, hext_pk, hq1, hq2, hroom, hwl, hcnP, hmI, hrP, hnF⟩,
        hnone (fun h => hne h.2.1)⟩
    · delta FrameA FrameB
      rw [hrbx] at hm
      have hm' := Satisfies.mono (dd_none_room hq1 hPD hFD hA hrt') hm
      xsep hm'
  ·
    rename_i hc1 hc2 hc3
    have hle : aRP T a ≤ aMI T a := by
      simp only [BitVec.ult, hmil, hrpl, decide_eq_false_iff_not] at hc2
      lia
    have hne : ¬ (args.drop (aCnP T a)).length = aMI T a - aRP T a := by
      intro he
      have hx : s.regs.rax.toBitVec = BitVec.ofNat 64 (aMI T a) - BitVec.ofNat 64 (aRP T a) := by
        apply BitVec.eq_of_toNat_eq
        rw [hrax, BitVec.toNat_sub, hmil, hrpl]
        rw [List.length_drop] at he
        lia
      rw [hx] at hc3
      simp at hc3
    xcut (.none g)
    · exact ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩,
        hal, hrep, hgeo, henv, hka, hext, hφ, hext_pk, hq1, hq2, hroom, hwl, hcnP, hmI, hrP, hnF⟩,
        hnone (fun h => hne h.2.2)⟩
    · delta FrameA FrameB
      rw [hrbx] at hm
      have hm' := Satisfies.mono (dd_none_room hq1 hPD hFD hA hrt') hm
      xsep hm'
  ·
    rename_i hc1 hc2 hc3
    have hg1 : params.length = aCnP T a := by
      rw [hw6] at hc1
      have := congrArg BitVec.toNat hc1
      rw [hpl, hcl] at this
      exact this
    have hle : aRP T a ≤ aMI T a := by
      simp only [BitVec.ult, hmil, hrpl, decide_eq_false_iff_not] at hc2
      lia
    have hg3 : (args.drop (aCnP T a)).length = aMI T a - aRP T a := by
      have := congrArg BitVec.toNat hc3
      rw [hrax, BitVec.toNat_sub, hmil, hrpl] at this
      rw [List.length_drop]
      lia
    have hmod := hrun
    rw [if_pos ⟨hg1, hle, hg3⟩] at hmod
    have eo : ∀ (st : MachineData), st.regs.rax.toBitVec = a.rt →
        (sigPA nd).out a.a (some (⟨fd, args.drop (aCnP T a), lvls, params⟩, pd)) st a.rt g.rt =
          (∃∗ ws : List (BitVec 64), ⌜PartsIn a.rt ws a.rt.toNat ⟨fd, args.drop (aCnP T a), lvls, params⟩ pd⌝ ∗
            RoomWords a.rt g.rt ws) := by
      intro st h
      simp only [sigPA]
      rw [h]
    xend
    refine ConLecheX86.F2.Prove.F11.ibKW.out_ret T (some (⟨fd, args.drop (aCnP T a), lvls, params⟩, pd)) g.σ g.x g.φ g.rt ?_ hdf
      ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ⟨⟨hmod, ?_, hrep, hgeo, hka, hext, hφ, hext_pk, by lia, hroom⟩, henv⟩ ?_
    · show s.regs.rsp.toBitVec + 112#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · refine ⟨Iff.intro (fun h => ?_) (fun h => by cases h), ?_⟩
      · have h0 : a.rt = 0#64 := by rw [← hrbx]; exact h
        rw [h0] at hpos
        exact absurd hpos (by decide)
      ·
        intro p pd' hv
        cases hv
        exact ⟨hhfd, hhpd, hlv32⟩
    · have h16 : aCnP T a ≤ args.length →
          s.regs.rdx.toBitVec.toNat = (qA T g params pd fd).toNat + 4 * aCnP T a := by
        intro hc
        rw [hrdx hc]
        exact toN _ _ (by lia)
      have h8 : (g.w.getD 1 0#64).toNat = fd.length := by
        rw [hw1, hfdl, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by lia)
      have h32 : (g.w.getD 4 0#64).toNat = lvls := by
        rw [hw4, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlv32 (by decide))
      have h48 : (g.w.getD 6 0#64).toNat = params.length := by rw [hw6, hpl]
      have h64 : (g.w.getD 8 0#64).toNat = pd.length := by rw [hw8, hcl, hpdl]
      rw [hrbx] at hm
      have hm1 := Satisfies.mono (dd_out_words (cnP := aCnP T a) (lvls := lvls) hr8 hq8 hq1 hPD hFD hA hrt' hw0
        h8 hrax h16 h32 hw5 h48 hw7 h64 hhp (fun h hh => ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 (hhpd h hh))
        (fun h hh => ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 (hhfd h hh)) hhar) hm
      have hm2 := Satisfies.mono (sepConj_mono_right (frameA_regions (SepProp.entails_refl _)
        (SepProp.entails_refl _))) hm1
      have e104 : (s.regs.rsp.toBitVec + 104#64).toNat = t.regs.rsp.toBitVec.toNat := by rw [htsp]
      rw [htsp, frame13s (lo := a.lo) (p := s.regs.rsp.toBitVec) (by rw [e104]; lia), eo _ hrbx,
        show (sigPA nd).xcells a.a = emp from rfl, emp_sepConj]
      xsep hm2

end ConLecheX86.F2.Prove.F11.Iota.PA
