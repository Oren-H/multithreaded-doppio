import ConLecheX86.F2.Prove.F11.Iota.RecOfCuts
import ConLecheX86.F2.Prove.F11.Iota.RecOfSeg
import ConLecheX86.F2.Prove.F11.Iota.PartsAtForms
import ConLecheX86.F2.Prove.F11.Iota.RecOfGrow
import ConLecheX86.F2.Prove.F11.Iota.RecOfTele
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53
import ConLecheX86.F2.Prove.F11.G4T.K53Erase
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.Iota.RecOfBase
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.SpineC2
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
import ConLecheX86.F2.Prove.F11.G2.AbsSorts
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.Iota.RecOfEntry
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11 (ibAllocC)
open ConLecheX86.F2.Prove.F5.Spine (spineLenC2 spineFillC2)
open ConLecheX86.F2.Prove.F11.Iota.RecOfC

namespace ConLecheX86.F2.Prove.F11.Iota.RecOf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

variable [XHost] (T : TierI)

section Regions

variable (L : F2.Prove.F11.Leaf.EnvLink T.V) (nd nd1 nd2 : Nat)

theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Iota.IotaRecOf.code k)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsl : spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hmf : (minorsFromC T 0).Meets 0 (Kraken.Labels.label! "ib_minors_from"))
    (hsp : (PA.stripPisKW T nd1).Meets 0 (Kraken.Labels.label! "ib_strip_pis"))
    (h64 : 64 ≤ nd) (hnd1 : nd1 ≤ nd)
    (a : IArgs T IR) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 T L nd a R ra t).Region ((iotaRecOfC T L nd).Outcome 0 a R ra t) .entry :=
  RecOfE.r_entry T L nd nd1 hk hal hsl hsf hmf hsp h64 hnd1 a R ra t

set_option maxHeartbeats 1000000 in
theorem r_loop {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Iota.IotaRecOf.code k)
    (hdv : (dropVarsKWC T nd2).Meets 0 (Kraken.Labels.label! "ib_drop_vars"))
    (hnd2 : nd2 ≤ nd)
    (a : IArgs T IR) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts2 T L nd a R ra t).Region ((iotaRecOfC T L nd).Outcome 0 a R ra t) (.loop g) := by
  xenter hk
  obtain ⟨⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrep, hgeo, hxenv, hka, hext, hφ, hext_pk,
      hroomok, hrt'⟩, hrbx, hRv, hrbp, hr13, hjle, hpslen, hargs32, hnidx32, hrecinv, hlive, hdone,
      hmapM, hdisj⟩ := hpre
  have hws7 : 7 ≤ g.ws.length := by
    obtain ⟨⟨hR1, hR2, hR3⟩, -⟩ := hrecinv
    omega
  obtain ⟨⟨-, -, hregs, -, hφt, hlim, hneed, hroom⟩, hw⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (80 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have htspN : t.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 72 := by
    have hlt := s.regs.rsp.toBitVec.isLt
    have hne := hneed'
    rw [htsp] at hne ⊢
    rw [BitVec.toNat_add] at hne ⊢
    simp only [BitVec.toNat_ofNat] at hne ⊢
    omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) (by omega)
  rw [htsp, show s.regs.rsp.toBitVec + 72#64 - 72#64 = s.regs.rsp.toBitVec from by bv_omega] at hsr hsw
  have hwr : WrOK a.rt (8 * g.ws.length) :=
    WrOK.within hacc.2.1.2.2.2 (by
      have e : (a.rt - a.rt).toNat = 0 := by bv_omega
      rw [e]; have := hroomok.le2; omega)
  have hrdw : RdOK a.rt (8 * g.ws.length) := RdOK.of_wr hwr
  rw [← hrbx] at hwr hrdw
  simp only [LoopMem, ← hrbx]
  xrun hk
  ·
    have hcondT : s.regs.rbp.toBitVec.ult (g.ws.getD 6 0#64) = true := by assumption
    have hnpar : (g.ws.getD 6 0#64).toNat = g.args.length - g.nIdx := by
      obtain ⟨-, -, -, -, -, -, hnp, -, -, -, -, -⟩ := hrecinv
      rw [segW, show (g.R + 48 - a.rt.toNat) / 8 = 6 from by omega] at hnp
      exact hnp
    have hjlt : g.j < g.args.length - g.nIdx := by
      simp only [BitVec.ult, decide_eq_true_eq] at hcondT
      omega
    obtain ⟨hsr7, -, -, -, -, -, -, hPr, hP4, hPb, -, hrest⟩ := id hrecinv
    have hpar5 : (g.ws.getD 5 0#64).toNat = segW a.rt g.ws (g.R + 40) := by
      rw [segW, show (g.R + 40 - a.rt.toNat) / 8 = 5 from by omega]
    have hrt8 : a.rt.toNat % 8 = 0 := hroom.al_top
    have hmul : (s.regs.rbp.toBitVec * 4#64).toNat = 4 * g.j := by
      rw [BitVec.toNat_mul, hrbp]; simp only [BitVec.toNat_ofNat]; omega
    have haddr : (g.ws.getD 5 0#64) + s.regs.rbp.toBitVec * 4#64 =
        s.regs.rbx.toBitVec + BitVec.ofNat 64 (segW a.rt g.ws (g.R + 40) - a.rt.toNat + 4 * g.j) := by
      apply BitVec.eq_of_toNat_eq
      rw [hrbx] at *
      have := a.rt.isLt
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, hmul, hpar5]
      omega
    have hacc4 : RdOK ((g.ws.getD 5 0#64) + s.regs.rbp.toBitVec * 4#64) 4 := by
      rw [haddr]
      exact hrdw.sub _ _ (by omega)
    refine wpS_rdu' (a := s.regs.rbx.toBitVec) (ws := g.ws)
      (ea := (g.ws.getD 5 0#64) + s.regs.rbp.toBitVec * 4#64)
      (off := segW a.rt g.ws (g.R + 40) - a.rt.toNat + 4 * g.j) (by xent) ?_ (by omega) ?_ (fun hrd => ?_)
    · rw [hrbx, ← hpar5]
      have h1 : (g.ws.getD 5 0#64).toNat + 4 * g.j < 2 ^ 64 := by
        rw [hpar5]; have := a.rt.isLt; omega
      have h2 : a.rt.toNat ≤ (g.ws.getD 5 0#64).toNat := by rw [hpar5]; omega
      have h3 : (s.regs.rbp.toBitVec * 4#64).toNat = 4 * g.j := by
        rw [BitVec.toNat_mul, hrbp]; simp only [BitVec.toNat_ofNat]; omega
      rw [BitVec.toNat_sub, BitVec.toNat_add, h3]
      have := a.rt.isLt
      omega
    ·
      have := hPb
      omega
    · xrun hk
      have hcondT : s.regs.rbp.toBitVec.ult (g.ws.getD 6 0#64) = true := by assumption
      have hnpar : (g.ws.getD 6 0#64).toNat = g.args.length - g.nIdx := by
        obtain ⟨-, -, -, -, -, -, hnp, -, -, -, -, -⟩ := id hrecinv
        rw [segW, show (g.R + 48 - a.rt.toNat) / 8 = 6 from by omega] at hnp
        exact hnp
      have hjlt : g.j < g.args.length - g.nIdx := by
        simp only [BitVec.ult, decide_eq_true_eq] at hcondT
        omega
      have hjl : g.j < g.args.length := by omega
      have hgetj : g.args.getD g.j 0 = g.args[g.j] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some]
      have hmemj : g.args.getD g.j 0 ∈ g.args := by rw [hgetj]; exact List.getElem_mem hjl
      have hoff4 : (segW a.rt g.ws (g.R + 40) - a.rt.toNat + 4 * g.j) % 4 = 0 := by omega
      have hidx : (segW a.rt g.ws (g.R + 40) - a.rt.toNat + 4 * g.j) / 4
          = (segW a.rt g.ws (g.R + 40) - a.rt.toNat) / 4 + g.j := by omega
      refine wpS_callKW T (F := ?FC) (by xtgt) hdv
        ⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt', a.rl, ⟨g.nIdx, g.args.getD g.j 0⟩⟩
        ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal ?hdf
        ?hret ?hend
      case hrep => exact hrep
      case hacc => exact hka
      case hroom => exact hroomok
      case hxacc => exact trivial
      case hw => exact trivial
      case hdf => exact hdf
      case h14 => show s.regs.r14.toBitVec = a.S; rw [h14]; exact hS
      case h15 => show s.regs.r15.toBitVec = a.B; rw [h15]; exact hB
      case htop => exact Nat.le_trans hφ hφt
      case hlo => exact hlim
      case hneed =>
        show a.lo.toNat + nd2 + 8 ≤ s.regs.rsp.toBitVec.toNat
        omega
      case hal =>
        show s.regs.rsp.toBitVec.toNat % 16 = 0
        omega
      case hracc =>
        exact room_acc_mono hra (by show a.rt.toNat ≤ g.rt'.toNat; omega)
          (by show g.rt'.toNat ≤ a.rl.toNat; exact hroomok.le2)
      case hmem =>
        delta IAt
        dsimp only
        try simp only [SepProp.emp_sepConj]
        xent
      case harea =>
        have hb := harea.below (n := 80) (by omega)
        rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 from by
          rw [htsp]; bv_omega] at hb
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · simp only [← sepConj_assoc] at hm'
          exact any_frame hm'
      case hregs =>
        refine ⟨?_, ?_, (hlive _ hmemj).ext hext⟩
        · show s.regs.r13.toBitVec.toNat = g.nIdx
          exact hr13
        · have hv := hrest g.j hjl (Nat.le_refl _)
          rw [← hidx, segU32_off _ hoff4] at hv
          have hext64 : ∀ v : BitVec 32, (BitVec.setWidth 64 v).toNat = v.toNat := by
            intro v
            rw [BitVec.toNat_setWidth]
            have := v.isLt
            omega
          show (BitVec.setWidth 64 (BitVec.setWidth 32
              (g.ws.getD ((segW a.rt g.ws (g.R + 40) - a.rt.toNat + 4 * g.j) / 8) 0#64 >>>
                (8 * ((segW a.rt g.ws (g.R + 40) - a.rt.toNat + 4 * g.j) % 8))))).toNat
            = g.args.getD g.j 0
          rw [hgetj, ← hv, hext64]
      case hret =>
        intro s1 v σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 henv1
        delta IAt
        dsimp only
        simp only [SepProp.emp_sepConj]
        have hrt'eq : g.rt' = s.regs.rbx.toBitVec + BitVec.ofNat 64 (8 * g.ws.length) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, hrbx]
          have := a.rl.isLt
          have := hroomok.le2
          omega
        have hsize : rt1.toNat - g.rt'.toNat = 8 * ((rt1.toNat - g.rt'.toNat) / 8) := by
          have h1 : rt1.toNat % 8 = 0 := hroom1.al_top
          have h2 : g.rt'.toNat % 8 = 0 := hroomok.al_top
          omega
        refine wpS_room_grow' (F := ?FG) (a := s.regs.rbx.toBitVec) (ws := g.ws)
          (n := (rt1.toNat - g.rt'.toNat) / 8) ?hq (by have := rt1.isLt; omega)
          (fun ws2 hlen2 => ?hrest)
        case hq =>
          rw [← hrt'eq, ← hsize]
          xent
        case hrest =>
          have hrt1' : g.rt'.toNat ≤ rt1.toNat := hrt1
          have hroom1' : IbRoomOK a.rb rt1 a.rl := hroom1
          have hlen2' : (g.ws ++ ws2).length = g.ws.length + ws2.length := by simp
          have hnew : a.rt.toNat + 8 * (g.ws ++ ws2).length = rt1.toNat := by
            rw [hlen2', hlen2]
            have h1 : rt1.toNat % 8 = 0 := hroom1'.al_top
            have h2 : g.rt'.toNat % 8 = 0 := hroomok.al_top
            omega
          have hrecinv2 := LoopRec_append (ws2 := ws2) (h := hrecinv) (hps := by omega)
          have hdisj2 := Disj_append (ws2 := ws2) hrecinv hdisj
          have hwr2 : WrOK a.rt (8 * (g.ws ++ ws2).length) :=
            WrOK.within hacc.2.1.2.2.2 (by
              have e : (a.rt - a.rt).toNat = 0 := by bv_omega
              rw [e]
              have := hroom1'.le2
              omega)
          have hrdw2 : RdOK a.rt (8 * (g.ws ++ ws2).length) := RdOK.of_wr hwr2
          rw [← hrbx] at hwr2 hrdw2
          have hpar5' : (((g.ws ++ ws2).getD 5 0#64)).toNat = segW a.rt g.ws (g.R + 40) := by
            rw [getD_append_lt (by omega), segW, show (g.R + 40 - a.rt.toNat) / 8 = 5 from by omega]
          refine wpS_rdl' (a := s.regs.rbx.toBitVec) (ws := g.ws ++ ws2)
            (addr := s.regs.rbx.toBitVec + 40#64) (by xent) 5 (by omega) .W64 (by bv_omega)
            (fun hrd => ?_)
          xstep
          have hmul2 : (s.regs.rbp.toBitVec * 4#64).toNat = 4 * g.j := by
            rw [BitVec.toNat_mul, hrbp]
            simp only [BitVec.toNat_ofNat]
            omega
          have haddr2 : BitVec.setWidth 64 ((g.ws ++ ws2).getD 5 0#64) + s.regs.rbp.toBitVec * 4#64
              = s.regs.rbx.toBitVec
                + BitVec.ofNat 64 (segW a.rt g.ws (g.R + 40) - a.rt.toNat + 4 * g.j) := by
            apply BitVec.eq_of_toNat_eq
            have := a.rt.isLt
            rw [hrbx, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
              hmul2, hpar5']
            omega
          have hacc42 : WrOK (BitVec.setWidth 64 ((g.ws ++ ws2).getD 5 0#64)
              + s.regs.rbp.toBitVec * 4#64) 4 := by
            rw [haddr2]
            exact hwr2.sub _ _ (by omega)
          refine wpS_wru' (a := s.regs.rbx.toBitVec) (ws := g.ws ++ ws2)
              (ea := BitVec.setWidth 64 ((g.ws ++ ws2).getD 5 0#64) + s.regs.rbp.toBitVec * 4#64)
              (off := segW a.rt g.ws (g.R + 40) - a.rt.toNat + 4 * g.j)
              (v := BitVec.setWidth 32 s1.regs.rax.toBitVec) (by xent)
              (by
                rw [haddr2, hrbx]
                exact cell_off hPr hPb hjl (by have := a.rl.isLt; have := hroomok.le2; omega))
              (by omega) (by omega) (fun ws3 hmw hlen3 hsame3 hother3 hwords3 => ?_)
          xstep
          xstep
          xrun hk
          xcut (.loop { g with j := g.j + 1, σ := σ1, x := x1, φ := φ1, rt' := rt1,
                                ws := ws3, ps := g.ps ++ [v] })
          case mem =>
            simp only [LoopMem, ← hrbx]
            xsep hm
          case meas =>
            have h1 : (s.regs.rbp.toBitVec + 1#64).toNat = g.j + 1 := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, hrbp]
              have := hjl
              have := hargs32
              omega
            omega
          case pre =>
            have hrbp1 : (s.regs.rbp.toBitVec + 1#64).toNat = g.j + 1 := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, hrbp]
              have := hjl
              have := hargs32
              omega
            refine ⟨?_, hrbx, hRv, hrbp1, hr13, by omega, by simp [hpslen], hargs32, hnidx32,
              ?_, hlive, hdone, ?_, ?_⟩
            ·
              refine ⟨htsp, h14, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrep1,
                igeom_trans T hgeo hgeo1, ?_, hka1,
                hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hroom1',
                by show rt1.toNat = a.rt.toNat + 8 * ws3.length; rw [hlen3]; omega⟩
              · exact henv1.trans hxenv
            ·
              have hvv : (BitVec.setWidth 32 s1.regs.rax.toBitVec).toNat = v := by
                have hv32 : v < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hres1.2
                have hrax : s1.regs.rax.toBitVec.toNat = v := hres1.1
                rw [BitVec.toNat_setWidth, hrax]
                exact Nat.mod_eq_of_lt hv32
              have hsw40 : segW a.rt (g.ws ++ ws2) (g.R + 40) = segW a.rt g.ws (g.R + 40) :=
                segW_append (by omega)
              refine LoopRec_step (k := (segW a.rt g.ws (g.R + 40) - a.rt.toNat + 4 * g.j) / 4)
                hrecinv2 hpslen (by rw [hsw40]; try exact hidx) hlen3
                (by rw [hsame3]; exact hvv) hother3 (fun i hi => hwords3 i (by omega))
                hdisj2.1 hdisj2.2.1 hdisj2.2.2
            ·
              refine RecOfM.mapM_take_step (I := T.I) (xs := g.args.take (g.args.length - g.nIdx))
                (by simp only [List.length_take]; omega) hmapM ?_
              simp only [List.getElem_take]
              rw [← hgetj]
              exact hM1
            · refine Disj_step hrecinv2 (by rw [segW_append (by omega)]; try exact hidx)
                (fun i hi => hwords3 i ?_) hdisj2
              have h4 : (segW a.rt g.ws (g.R + 40) - a.rt.toNat) % 4 = 0 := by
                have := hP4
                have := hrt8
                have := hPr
                omega
              omega
  ·
    have hcond : s.regs.rbp.toBitVec.ult (g.ws.getD 6 0#64) = false := by assumption
    have hnpar : (g.ws.getD 6 0#64).toNat = g.args.length - g.nIdx := by
      obtain ⟨-, -, -, -, -, -, hnp, -, -, -, -, -⟩ := hrecinv
      rw [segW, show (g.R + 48 - a.rt.toNat) / 8 = 6 from by omega] at hnp
      exact hnp
    have hge : g.args.length - g.nIdx ≤ g.j := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hcond
      omega
    have hrt0 : 0 < a.rt.toNat := hw.2.2.1
    xend
    refine ConLecheX86.F2.Prove.F11.ibKW.out_ret T (some ⟨g.pre, g.minors, g.us, g.ps⟩) g.σ g.x g.φ g.rt'
      (by rw [htsp]; bv_omega) hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨⟨Done.at_end hdone hmapM hge, ?_, hrep, hgeo, hka, hext, hφ, hext_pk, by omega, hroomok⟩, hxenv⟩ ?_
    ·
      refine ⟨fun h0 => ?_, fun h => absurd h (by simp)⟩
      exfalso
      have e : s.regs.rbx.toBitVec = 0#64 := h0
      have h00 : a.rt.toNat = 0 := by rw [← hrbx, e]; rfl
      omega
    ·
      have hio : IotaRecIn a.rt g.ws s.regs.rbx.toBitVec.toNat
          ⟨g.pre, g.minors, g.us, g.ps⟩ := by
        rw [hrbx, ← hRv]
        exact LoopRec.toIotaRecIn hrecinv (by omega)
      have hlen' : g.rt'.toNat = a.rt.toNat + 8 * g.ws.length := hrt'
      simp only [sigIR, emp_sepConj, RoomWords]
      refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (SepProp.entails_trans
          (SepProp.entails_trans (pure_intro hlen') (pure_intro hio))
          (sepExists_intro (P := fun ws => ⌜IotaRecIn a.rt ws s.regs.rbx.toBitVec.toNat
              ⟨g.pre, g.minors, g.us, g.ps⟩⌝ ∗ ⌜g.rt'.toNat = a.rt.toNat + 8 * ws.length⌝ ∗
            (a.rt ↦₆₄* ws)) g.ws)))))))) ?_
      rw [← hrbx, frame9 (lo := a.lo) (r := t.regs.rsp.toBitVec) (by omega), htsp,
        show s.regs.rsp.toBitVec + 72#64 - 8#64 = s.regs.rsp.toBitVec + 64#64 from by bv_omega,
        show s.regs.rsp.toBitVec + 72#64 - 16#64 = s.regs.rsp.toBitVec + 56#64 from by bv_omega,
        show s.regs.rsp.toBitVec + 72#64 - 24#64 = s.regs.rsp.toBitVec + 48#64 from by bv_omega,
        show s.regs.rsp.toBitVec + 72#64 - 32#64 = s.regs.rsp.toBitVec + 40#64 from by bv_omega,
        show s.regs.rsp.toBitVec + 72#64 - 40#64 = s.regs.rsp.toBitVec + 32#64 from by bv_omega,
        show s.regs.rsp.toBitVec + 72#64 - 48#64 = s.regs.rsp.toBitVec + 24#64 from by bv_omega,
        show s.regs.rsp.toBitVec + 72#64 - 56#64 = s.regs.rsp.toBitVec + 16#64 from by bv_omega,
        show s.regs.rsp.toBitVec + 72#64 - 64#64 = s.regs.rsp.toBitVec + 8#64 from by bv_omega,
        show s.regs.rsp.toBitVec + 72#64 - 72#64 = s.regs.rsp.toBitVec from by bv_omega]
      xsep hm

end Regions

/-- **`ib_iota_rec_of` meets `iotaRecOfC T L nd`** for the code of `IotaRecOf.code` placed anywhere. -/
theorem iro_meets_code (L : F2.Prove.F11.Leaf.EnvLink T.V) {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.F11.Iota.IotaRecOf.code k) (nd nd1 nd2 : Nat) (h64 : 64 ≤ nd)
    (hnd1 : nd1 ≤ nd) (hnd2 : nd2 ≤ nd)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsl : spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hmf : (minorsFromC T 0).Meets 0 (Kraken.Labels.label! "ib_minors_from"))
    (hsp : (PA.stripPisKW T nd1).Meets 0 (Kraken.Labels.label! "ib_strip_pis"))
    (hdv : (dropVarsKWC T nd2).Meets 0 (Kraken.Labels.label! "ib_drop_vars")) :
    (iotaRecOfC T L nd).Meets 0 (Kraken.Labels.label! "ib_iota_rec_of") := by
  intro a R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal', hdf, _⟩ := hcall
  exact (cuts2 T L nd a R ra t).runs_label
    (fun
      | .entry => r_entry T L nd nd1 hk hal hsl hsf hmf hsp h64 hnd1 a R ra t
      | .loop g => r_loop T L nd nd2 hk hdv hnd2 a R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal', hargs, hacc⟩ hmem

theorem ib_iota_rec_of_meets (L : F2.Prove.F11.Leaf.EnvLink T.V) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_iota_rec_of k) (nd nd1 nd2 : Nat) (h64 : 64 ≤ nd)
    (hnd1 : nd1 ≤ nd) (hnd2 : nd2 ≤ nd)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsl : spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hmf : (minorsFromC T 0).Meets 0 (Kraken.Labels.label! "ib_minors_from"))
    (hsp : (PA.stripPisKW T nd1).Meets 0 (Kraken.Labels.label! "ib_strip_pis"))
    (hdv : (dropVarsKWC T nd2).Meets 0 (Kraken.Labels.label! "ib_drop_vars")) :
    (iotaRecOfC T L nd).Meets 0 (Kraken.Labels.label! "ib_iota_rec_of") :=
  iro_meets_code T L (XInfixAt.append_left (ConLecheX86.F2.Prove.F11.Iota.RecOf.Tele.code_eq_text ▸ hk)) nd nd1 nd2 h64 hnd1 hnd2
    hal hsl hsf hmf hsp hdv

end ConLecheX86.F2.Prove.F11.Iota.RecOf
