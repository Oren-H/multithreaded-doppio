import ConLecheX86.F2.Prove.F11.G2.ConsCtors
import ConLecheX86.Compose.Bridge.Ovl
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.ConsEnvKeep
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G2.OvlPushKeep
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F11.G4.P3Nfs
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F11.StreamRecs
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G2.ConsAfterDesc

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.G2.ConsAfterDesc
open_if_ns ConLecheX86.Prove.F11.G2.ConsAfterDesc
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G2

open_if_ns ConLecheX86.F2.Prove.F11.G2
open ConLecheX86.F2.Prove.F11.G2.ConsCtors

/-! ## Small facts -/

variable [XHost] (T : TierI)

/-! ## The obligation -/

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 1000000 in
theorem after_desc {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.G2.ConsCtors.code k) (nd : Nat)
    (CR : T.V.Env → BitVec 64 → CInfoH → Prop)
    (L : F2.Prove.F11.Leaf.EnvLink T.V)
    (hcm : (crecMakeECK T L CR nd).Meets 0 (Kraken.Labels.label! "ib_crec_make"))
    (hpu : (ovlPushECK T L CR nd).Meets 0 (Kraken.Labels.label! "ovl_push")) :
    ∀ (a : IArgs T ShA) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T),
      ConsCtors.AfterDesc T L nd k a R ra t s g := by
  intro a R ra t s g
  intro s3 cw x1 φ1 rt1 hpre0 hjl hcwIn hcwl hdesc hlv hrax hbx hsp3 hbp h12 h13 h14s h15s hdf3 hkept3
    hrep1 hgeo1 hka1 hφ1 hpk1 hrt1 hroom1 hwr hkeep1
  obtain ⟨⟨htsp, hrbx, hrbp, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16,
    hin, hH, hrep, hgeo, hka, hφ, hφ_pk, hrt, hroom, -⟩, hpos, ⟨heIn, hel, hname, hnct, hcs⟩, hj, hr12,
    hview, hgen⟩ := hpre0
  obtain ⟨-, -, ⟨-, -, hlive, htop⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  have hxa : a.σ.store.Ext g.σ.store := by
    rw [ConLecheX86.F2.Prove.F11.G2.ConsCtors.store_of_gen T hgen]; exact Store.Ext.refl _
  obtain ⟨-, hra, ⟨hRacc, hbacc⟩, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (48 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hsp3' : s3.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp3]
  have hs40 : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 40) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hsN : s3.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat := by rw [hsp3']
  have hts : t.regs.rsp.toBitVec - 40#64 = s3.regs.rsp.toBitVec := by
    rw [hsp3', htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by lia)
  rw [hts] at hsr hsw
  have harea3 : StackArea a.lo (s3.regs.rsp.toBitVec - 8#64) := by
    have h48 := harea.below (n := 48) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s3.regs.rsp.toBitVec - 8#64 by
      rw [hsp3', htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h48
  have htsp3 : t.regs.rsp.toBitVec = s3.regs.rsp.toBitVec + 40#64 := by rw [hsp3']; exact htsp
  have hbx3 : s3.regs.rbx.toBitVec = a.a.pa := by rw [hbx]; exact hrbx
  have hbp3 : s3.regs.rbp.toBitVec = MsAddr g.hdr g.i := by rw [hbp]; exact hrbp
  have h123 : s3.regs.r12.toBitVec = CsAddr g.hdr g.e g.j := by rw [h12]; exact hr12
  have h133 : s3.regs.r13.toBitVec.toNat = a.a.p.members.length - g.i := by rw [h13]; exact hr13
  have h143 : s3.regs.r14.toBitVec = a.S := by rw [h14s, h14]; exact hS
  have h153 : s3.regs.r15.toBitVec = a.B := by rw [h15s, h15]; exact hB
  have h14t : s3.regs.r14 = t.regs.r14 := by rw [h14s]; exact h14
  have h15t : s3.regs.r15 = t.regs.r15 := by rw [h15s]; exact h15
  have hkept3' : Kept t s3 := ⟨hkept3.1.trans hkept.1, hkept3.2.1.trans hkept.2.1,
    hkept3.2.2.1.trans hkept.2.2.1, hkept3.2.2.2.trans hkept.2.2.2⟩
  have hneedS : a.lo.toNat + nd + 8 ≤ s3.regs.rsp.toBitVec.toNat := by lia
  have halS : s3.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hjn : g.j < (hi32 g.e 2).toNat := by rw [hnct]; exact hjl
  have hn32 := (hi32 g.e 2).isLt
  have hrtle : a.rt.toNat ≤ rt1.toNat := by lia
  have hgrt : g.rt.toNat ≤ rt1.toNat := by lia
  have hφ1' : φ1 ≤ fuelTop := by lia
  have hracc1 : IbRoomAcc a.S rt1 a.rl := hra.mono hrtle hroom1.le2
  have hcwIn' : InRO a.a.R s3.regs.r12.toBitVec cw := by rw [h123]; exact hcwIn
  have heIn' : InRO a.a.R s3.regs.rbp.toBitVec g.e := by rw [hbp3]; exact heIn
  have hin' : InRO a.a.R s3.regs.rbx.toBitVec g.hdr := by rw [hbx3]; exact hin
  have hnode : ∃ v, g.σ.store.node? (ConLecheX86.Prove.F11.G2.ConsCtors.ctorCI a.a.p g.i g.j).cv.name = some (.n v) :=
    ConLecheX86.Prove.F11.G2.ConsCtors.LiveNm.node hlv.1.2.1
  simp only [ConLecheX86.Prove.F11.G2.ConsCtors.b2tail, List.drop_succ_cons, List.drop_zero]
  refine wpS_conseq (M' := SepProp.Satisfies (ROCells a.a.R ∗ ((g.rt ↦₆₄* ConLecheX86.Prove.F11.G2.ConsCtors.descW cw g.hdr g.e) ∗
      DRest T a R ra t s3 g x1 φ1 rt1))) (fun m hm => ?_) ?_
  · refine ConLecheX86.Prove.F11.G2.ConsCtors.give3_sat hcwIn' heIn' hin' (Satisfies.mono ?_ hm)
    delta DMem DRest
    rw [hsp3', h12, hbp, hbx]
    xent
  · xrun hk
    refine F2.Prove.F11.wpS_callIE T (F := ?F1) (by xtgt) hcm
      (⟨a.S, a.B, g.fe, x1, g.σ, φ1, a.lo, a.lim, a.rb, rt1, a.rl,
        ⟨g.rt, ConLecheX86.Prove.F11.G2.ConsCtors.descW cw g.hdr g.e, ConLecheX86.Prove.F11.G2.ConsCtors.ctorCI a.a.p g.i g.j, a.a.b, a.a.R, []⟩⟩ : IArgs T CmA)
      ?hmem ?h14c ?h15c ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal
      ?hdf ?hret ?hend
    case hxargs => trivial
    case hmem =>
      delta IAt DRest
      simp only [WRCells]
      xent
    case h14c => exact h143
    case h15c => exact h153
    case hregs => exact ⟨rfl, hrax, hdesc, hlv, htop⟩
    case hrep => exact hrep1
    case htop => exact hφ1'
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd + 8 ≤ s3.regs.rsp.toBitVec.toNat; exact hneedS
    case hroom => exact hroom1
    case hacc => exact hka1
    case hracc => exact hracc1
    case hxacc => exact ⟨RdOK.of_wr hwr, hbacc, hRacc, trivial⟩
    case harea => exact harea3
    case hal => show s3.regs.rsp.toBitVec.toNat % 16 = 0; exact halS
    case hdf => first | rfl | exact hdf3
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept3' ?_))
      · first | (rw [F7.callEntry_r14]; exact h14t) | exact h14t
      · first | (rw [F7.callEntry_r15]; exact h15t) | exact h15t
      · xabsorb hm'
    case hret =>
      intro r1 v σ2 x2 φ2 rt2 hM2 _ hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2 hx2all
      obtain ⟨hx2, hk2⟩ := hx2all
      cases v
      have hσ2 : σ2 = g.σ := by cases hM2; rfl
      subst hσ2
      dsimp only at hrep2 hgeo2 hka2 hφ2 hrt2 hroom2 hx2 ⊢
      rw [iat_pure_r]
      refine ConLecheX86.Prove.F11.G2.ConsCtors.wpS_pure_mem (fun hrt2eq => ?_)
      subst hrt2eq
      refine wpS_conseq (fun m hm => Satisfies.mono (iat_mono T _ _ _ _ _ _
        (sepConj_mono_left (ConLecheX86.Prove.F11.G2.ConsAfterDesc.descW_region g.rt cw g.hdr g.e))) hm) ?_
      delta IAt
      try dsimp only
      simp only [WRCells, sepConj_emp]
      xrun hk
      refine F2.Prove.F11.wpS_callIE T (F := ?F2) (by xtgt) hpu
        (⟨a.S, a.B, g.fe, x2, g.σ, φ2, a.lo, a.lim, a.rb, rt2, a.rl,
          ⟨r1.regs.rax.toBitVec, ConLecheX86.Prove.F11.G2.ConsCtors.ctorCI a.a.p g.i g.j⟩⟩ : IArgs T OvA)
        ?hmemP ?h14P ?h15P ?hregsP ?hwP ?hrepP ?htopP ?hloP ?hneedP ?hroomP ?haccP ?hraccP ?hxaccP
        ?hareaP ?halP ?hdfP ?hretP ?hendP
      case hmemP =>
        delta IAt
        simp only [emp_sepConj, sepConj_emp]
        xent
      case h14P => exact h143
      case h15P => exact h153
      case hregsP => exact ⟨rfl, hnode, ConLecheX86.Compose.Bridge.ovl_pushOK_of_desc hrep2.1.wf hdesc hlv⟩
      case hrepP => exact hrep2
      case htopP => exact Nat.le_trans hφ2 hφ1'
      case hloP => exact hlim
      case hneedP => show a.lo.toNat + nd + 8 ≤ s3.regs.rsp.toBitVec.toNat; exact hneedS
      case hroomP => exact hroom2
      case hwP => exact hx2
      case haccP => exact hka2
      case hraccP => exact hracc1
      case hxaccP => trivial
      case hareaP => exact harea3
      case halP => show s3.regs.rsp.toBitVec.toNat % 16 = 0; exact halS
      case hdfP => first | rfl | exact hdf3
      case hendP =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept3' ?_))
        · first | (rw [F7.callEntry_r14]; exact h14t) | exact h14t
        · first | (rw [F7.callEntry_r15]; exact h15t) | exact h15t
        · xabsorb hm'
      case hretP =>
        intro r2 v σ3 x3 φ3 rt3 hM3 _ hrep3 hgeo3 hka3 hext3 hφ3 hext3_pk hrt3 hroom3 hk3
        cases v
        have hσ3 : σ3 = T.I.bumpGen g.σ := by cases hM3; rfl
        subst hσ3
        dsimp only at hrep3 hgeo3 hka3 hφ3 hrt3 hroom3 ⊢
        rw [iat_pure_r]
        refine ConLecheX86.Prove.F11.G2.ConsCtors.wpS_pure_mem (fun hrt3eq => ?_)
        subst hrt3eq
        have hcnt : BitVec.ofNat 64 ((BitVec.setWidth 32 (g.e.getD 2 0#64 >>> 32)).toNat - g.j) - 1#64 =
            BitVec.ofNat 64 ((BitVec.setWidth 32 (g.e.getD 2 0#64 >>> 32)).toNat - (g.j + 1)) :=
          ConLecheX86.Prove.F11.G2.ConsAfterDesc.cnt_dec _ _ hjn hn32
        delta IAt
        try dsimp only
        xrun hk
        xcut (.ctor ⟨g.i, g.j + 1, g.hdr, g.e, g.fe.pushOvl (ConLecheX86.Prove.F11.G2.ConsCtors.ctorCI a.a.p g.i g.j), x3, φ3, rt3,
          T.I.bumpGen g.σ⟩)
        · refine ⟨⟨htsp3, hbx3, hbp3, h133, h14t, h15t, by first | rfl | exact hdf3, hkept3', hS, hB,
            ⟨s0, hs0, hargs, hacc⟩, hal16, hin, hH, hrep3,
            ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1 (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo2 hgeo3)), hka3,
            Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ)),
            ConLecheX86.F2.Prove.F7.KPadsKept.trans hxa hext3
              (ConLecheX86.F2.Prove.F7.KPadsKept.trans hxa hext2
                (ConLecheX86.F2.Prove.F7.KPadsKept.trans hxa (Store.Ext.refl _) hφ_pk hpk1) hext2_pk) hext3_pk,
            hrtle, hroom3,
            (hkeep1.trans hk2).trans hk3⟩,
            hpos, ⟨heIn, hel, hname, hnct, hcs⟩, hjl, ?_, ?_, ?_⟩
          · show s3.regs.r12.toBitVec + 24#64 = CsAddr g.hdr g.e (g.j + 1)
            rw [h123]; exact ConLecheX86.Prove.F11.G2.ConsAfterDesc.csaddr_succ g.hdr g.e g.j
          · rw [← ConLecheX86.Prove.F11.G2.ConsCtors.restV_step _ _ _ _ hjl]; exact hview
          · exact gen_step T hjl hgen
        · rw [hcnt] at hm
          try simp only [WRCells, sepConj_emp] at hm
          show m ⊨ _
          delta LRest
          dsimp only
          rw [← junk_join hrt hgrt, show rt3.toNat - g.rt.toNat = 64 from by lia]
          xnormt
          xsep hm
        · show (a.a.p.members.length - g.i - 1) * 2 ^ 33 + ((hi32 g.e 2).toNat - (g.j + 1)) + 1 <
            (a.a.p.members.length - g.i - 1) * 2 ^ 33 + ((hi32 g.e 2).toNat - g.j) + 1
          lia

end ConLecheX86.F2.Prove.F11.G2.ConsAfterDesc
