import ConLecheX86.F2.Prove.F11.G4.P3Seeds
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P3Nfs
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4.P3SpecSF
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.EFormMono
import ConLecheX86.F2.Prove.F11.Nest.EFormWeaken
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F11.G2.IdxSorts
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.P3SeedsDs
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.F2.Prove.F11.G4.P3.ClassSeedsProof
open_if_ns ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P3

open ConLecheX86.Prove.F11.G4T
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4T ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P3
open ConLecheX86.F2.Prove.F11.G4.P3.ClassSeeds
open ConLecheX86.Prove.F11.G4.P3.ClassSeeds (NctxRO Args TmajSeedRO msSeedRO cells regs KeyMade SeedsMade seedsEnd SeedsGaps out sig)
open ConLecheX86.Prove.F11.G4.P3.ClassesNfsProof (wpS_exP wpS_callA am_bind_ok allLive_ext ro_HsRO msRO_append)

variable [XHost] (T : TierI)

/-! ## The seeds made, one more -/

theorem IAt_xc {β : Type} {y : IArgs T β} {x : KImg T.V} {φ : Nat} {rt : BitVec 64} {X X' : SepProp}
    {r : BitVec 64} {F : SepProp} (h : X ⊢ X') : IAt T y x φ rt X r F ⊢ IAt T y x φ rt X' r F := by
  delta IAt
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left h)))

set_option maxHeartbeats 8000000 in
theorem r_ds {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.code k) (nd : Nat)
    (hno : ∀ S B x, SepProp.NoRO (KCells T.V S B x))
    (hra0 : (replaceAppsEC T nd).Meets 0 (Kraken.Labels.label! "ib_replace_apps"))
    (hrf : (replaceFVarsEC T nd).Meets 0 (Kraken.Labels.label! "ib_replace_fvars"))
    (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (h : H T) :
    (cuts2 T nd a R ra t).Region ((seedsEqC T nd).Outcome 0 a R ra t) (.ds h) := by
  obtain ⟨S, B, fe, x0, σ0, φ0, lo, lim, rb, rt0, rl, ⟨cA, cw, ctx, hA, holes, msA, ms⟩⟩ := a
  obtain ⟨g, M, tm, dA, j, σ, x, φ, rt, ws⟩ := h
  xenter hk
  obtain ⟨⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, hrbx, hrbp, hMi, hmemb, hok, hrdx,
    h12, h13, hj, hwl, hdone, hvl, hdal, hdd, hrep, hgeo, hka, hext, hφ, hext_pk, hdA1, hdA2, hroom, hnc, hvsl, hwsl, hdas, henv⟩ := hpre
  dsimp only at hS hB hrbx hrbp hMi hmemb hok hrdx h12 h13 hj hwl hdone hvl hdal hdd hrep hgeo hka hext hφ hext_pk hdA1 hdA2 hroom hnc
  obtain ⟨-, -, ⟨hdi, hsi, hdx, hcx, h8, hnms, hlv, hlive, hindl, hpls⟩, -, hφt, hlim, hneed, -⟩ := id hargs.1
  obtain ⟨-, hra, -, harea⟩ := id hacc
  dsimp only at hdi hsi hdx hcx h8 hnms hlv hlive hindl hpls hφt hlim hneed hra harea
  rw [hs0] at hneed harea
  have hneed' : lo.toNat + (nd + 112) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hts : t.regs.rsp.toBitVec - 104#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 104) (by omega)
  rw [hts] at hsr hsw
  obtain ⟨hil, hMeq⟩ := List.getElem?_eq_some_iff.1 hMi
  have hnpc : M.nPc < 2 ^ 32 := by have := hok.npc; unfold TmNPc at this; rw [← this]; exact BitVec.isLt _
  have hind : M.ind < 2 ^ 32 := by have := hok.ind; unfold TmInd at this; rw [← this]; exact BitVec.isLt _
  have hlvs : M.lvls < 2 ^ 32 := by have := hok.lvls; unfold TmLvls at this; rw [← this]; exact BitVec.isLt _
  have hnds : M.ds.length = M.nPc := hok.nds
  have hle2 := hroom.le2
  have hrl := rl.isLt
  have hW := hra.2.2.2
  have hr12n : s.regs.r12.toBitVec.toNat = rt0.toNat + 8 + 24 * g.vs.length := by
    rw [h12, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have : rt0.toNat + 8 + 24 * g.vs.length < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt (b := 2 ^ 64) (show rt0.toNat + 8 % 2 ^ 64 < 2 ^ 64 by omega)]
    rw [Nat.mod_eq_of_lt (show 24 * g.vs.length < 2 ^ 64 by omega)]
    simp only [Nat.reducePow, Nat.reduceMod]
    omega
  have hr12w : WrOK s.regs.r12.toBitVec 24 := by
    refine WrOK.within hW ?_
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega), hr12n]; omega
  simp only [DsMem, ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.KeyPart]
  xrun hk
  ·
    have hjl := ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.ult_true hnpc (by assumption)
    have hjlt : j < M.nPc := by omega
    have hjd : j < M.ds.length := by omega
    obtain ⟨hcl, hk0, hnp, hlv7, hpl, hrdc⟩ := id hnc
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, rfl⟩ := ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.cw8 hcl
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ := ClassesNfsProof.tm8 hok
    simp only [tmDs, List.getD_cons_succ, List.getD_cons_zero]
    refine wpS_exP (φ := fun vs : List (BitVec 32) => vs.map BitVec.toNat = M.ds ∧ RdOK w3 (4 * vs.length))
      (G := fun vs => w3 ↦₃₂ᵣ* vs) (F := ?Fd) (by show _ ⊢ HsRO w3 M.ds ∗ ?Fd; xent) (fun vs hvs => ?_)
    have hvl' : vs.length = M.nPc := by rw [← hnds, ← hvs.1, List.length_map]
    have hjv : s.regs.r13.toBitVec.toNat < vs.length := by omega
    have hvj : (vs.getD s.regs.r13.toBitVec.toNat 0#32).toNat = M.ds[j] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjv, Option.getD_some]
      have e := congrArg (fun l => l[j]?) hvs.1
      simp only [List.getElem?_map, List.getElem?_eq_getElem hjd, List.getElem?_eq_getElem (by omega : j < vs.length)] at e
      simp only [h13]
      exact Option.some.inj e
    have hrd3 : RdOK (w3 + s.regs.r13.toBitVec * 4#64) 4 := by
      refine RdOK.within hvs.2 ?_
      rw [show w3 + s.regs.r13.toBitVec * 4#64 - w3 = s.regs.r13.toBitVec * 4#64 by bv_omega, BitVec.toNat_mul,
        BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [ConLecheX86.Prove.F9.words32RO_splitB w3 s.regs.r13.toBitVec vs hjv]
    have hr0 : RdOK cA 4 := by have := hrdc.sub 0 4 (by omega); simpa using this
    have hr4 : RdOK (cA + 4#64) 4 := hrdc.sub 4 4 (by omega)
    have hr8 : RdOK (cA + 8#64) 8 := hrdc.sub 8 8 (by omega)
    have hr60 : RdOK (cA + 60#64) 4 := hrdc.sub 60 4 (by omega)
    have hrb24 : RdOK (s.regs.rbx.toBitVec + 24#64) 8 := hrdx.sub 24 8 (by omega)
    simp only [Frame, pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp, BitVec.add_assoc,
      BitVec.reduceAdd]
    xrun hk
    have hpack : ((w3 ↦₃₂ᵣ* List.take s.regs.r13.toBitVec.toNat vs) ∗
        ((w3 + s.regs.r13.toBitVec * 4#64) ↦₃₂ᵣ vs.getD s.regs.r13.toBitVec.toNat 0#32) ∗
        ((w3 + (s.regs.r13.toBitVec * 4#64 + 4#64)) ↦₃₂ᵣ* List.drop (s.regs.r13.toBitVec.toNat + 1) vs)) ⊢
        HsRO w3 M.ds := by
      rw [← BitVec.add_assoc, ← ConLecheX86.Prove.F9.words32RO_splitB w3 s.regs.r13.toBitVec vs hjv]
      exact Entails.sepExists_right vs (SepProp.pure_intro hvs)
    refine ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.wpS_ent (sepConj_mono_left hpack) ?_
    have hr := s.regs.rsp.toBitVec.isLt
    have hs104 : s.regs.rsp.toBitVec.toNat + 104 = t.regs.rsp.toBitVec.toNat := by
      have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 104) % 2 ^ 64 := by
        rw [htsp, BitVec.toNat_add]; rfl
      have : (t.regs.rsp.toBitVec - 104#64).toNat = t.regs.rsp.toBitVec.toNat - 104 := by
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := t.regs.rsp.toBitVec.isLt; omega
      rw [hts] at this
      omega
    have harea' : StackArea lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 112) (by omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega]
        at this
    have hMm : M ∈ ms := by rw [← hMeq]; exact List.getElem_mem hil
    refine F2.Prove.F11.wpS_callIE _ (F := ?F1) (by xtgt) hra0
      (⟨S, B, fe, x, σ, φ, lo, lim, rb, rt, rl, ⟨c1, ctx.names, ctx.lvls, ctx.nP, M.ds[j]⟩⟩ : IArgs T RaA) ?hmem ?h14
      ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case hxargs => trivial
    case hmem => delta IAt; dsimp only; xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      have hlv32 : ctx.lvls < 2 ^ 32 := by rw [← hlv7]; exact BitVec.isLt _
      have hnP32' : ctx.nP < 2 ^ 32 := by rw [← hnp]; exact BitVec.isLt _
      have hk032 : ctx.names.length < 2 ^ 32 := by rw [← hk0]; exact BitVec.isLt _
      have hsum : ctx.nP + ctx.names.length ≤ 2 ^ 64 := by omega
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, hlv32, hsum⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 c0)).toNat = ctx.names.length
        rw [ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.zext_toNat]; exact hk0
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (c7 >>> 32))).toNat = ctx.lvls
        rw [ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.zext_toNat]; exact hlv7
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (c0 >>> 32))).toNat = ctx.nP
        rw [ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.zext_toNat]; exact hnp
      · show (BitVec.setWidth 64 (vs.getD s.regs.r13.toBitVec.toNat 0#32)).toNat = M.ds[j]
        rw [ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.zext_toNat]; exact hvj
      · exact (allLive_ext hext (hlive M hMm)) _ (List.getElem_mem hjd)
      · exact ConLecheX86.Link.isSome_decodeLs_ext hext hlv
    case hrep => exact hrep
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hroom => exact hroom
    case hacc => exact hka
    case hracc => exact ConLecheX86.Prove.F11.IbRoomAcc.mono hra (by show rt0.toNat ≤ rt.toNat; omega) hle2
    case hxacc => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · exact ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.end_R (by xent) hm'
    case hret =>
      intro s1 v1 σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 henv1
      delta IAt
      dsimp only
      xrun hk
      have hv1 : v1 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hres1.2
      have hnP32 : ctx.nP < 2 ^ 32 := by rw [← hnp]; exact BitVec.isLt _
      have hφfv : (fvWords T ⟨S, B, fe, x0, σ0, φ0, lo, lim, rb, rt0, rl,
            ⟨cA, [c0, c1, c2, c3, c4, c5, c6, c7], ctx, hA, holes, msA, ms⟩⟩).length = 5 ∧
          (fvWords T ⟨S, B, fe, x0, σ0, φ0, lo, lim, rb, rt0, rl,
            ⟨cA, [c0, c1, c2, c3, c4, c5, c6, c7], ctx, hA, holes, msA, ms⟩⟩).getD 0 0#64 = 1#64 ∧
          ((fvWords T ⟨S, B, fe, x0, σ0, φ0, lo, lim, rb, rt0, rl,
            ⟨cA, [c0, c1, c2, c3, c4, c5, c6, c7], ctx, hA, holes, msA, ms⟩⟩).getD 2 0#64).toNat = ctx.params.length ∧
          ((fvWords T ⟨S, B, fe, x0, σ0, φ0, lo, lim, rb, rt0, rl,
            ⟨cA, [c0, c1, c2, c3, c4, c5, c6, c7], ctx, hA, holes, msA, ms⟩⟩).getD 4 0#64).toNat = holes.length ∧
          RdOK (s.regs.rsp.toBitVec + 32#64) 40 := by
        refine ⟨rfl, rfl, ?_, ?_, hsr.sub 32 40 (by omega)⟩
        · show (BitVec.ofNat 64 ctx.nP).toNat = ctx.params.length
          rw [BitVec.toNat_ofNat, hpl, Nat.mod_eq_of_lt (by omega)]
        · show (BitVec.ofNat 64 holes.length).toNat = holes.length
          have := s0.regs.rdx.toBitVec.isLt
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine wpS_callF T (by xtgt) hno hrf
        (⟨S, B, fe, x1, σ1, φ1, lo, lim, rb, rt1, rl,
          ⟨s.regs.rsp.toBitVec + 32#64, fvWords T ⟨S, B, fe, x0, σ0, φ0, lo, lim, rb, rt0, rl,
            ⟨cA, [c0, c1, c2, c3, c4, c5, c6, c7], ctx, hA, holes, msA, ms⟩⟩, .keyMap ctx.params holes, v1⟩⟩ :
          IArgs T RfA) (F := ?F2) ?hm2 ?h14b ?h15b ?hrg2 hrep1 ?htop2 hlim ?hneed2 hroom1 hka1 ?hracc2 ?harea2 ?hal2
          ?hdf2 ?hret2 ?hend2
      case hm2 =>
        dsimp only
        refine SepProp.entails_trans (Q := (HsRO c4 ctx.params ∗ HsRO hA holes) ∗ ?R0) (by xent) ?_
        refine SepProp.entails_trans (sepConj_mono_left (Lend.dup ((ro_HsRO _ _).sepConj (ro_HsRO _ _)))) ?_
        refine SepProp.entails_trans ?_ (sepConj_mono_right (IAt_xc T (ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.fv_intro hφfv)))
        simp only [fvWords, List.getD_cons_succ, List.getD_cons_zero]
        delta IAt
        xent
      case h14b => rw [h14]; exact hS
      case h15b => rw [h15]; exact hB
      case hrg2 =>
        have hr1 : s1.regs.rax.toBitVec.toNat = v1 := hres1.1
        refine ⟨rfl, ?_, hres1.2, ?_⟩
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = v1
          rw [ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.zext32 _ (by rw [hr1]; exact hv1)]; exact hr1
        ·
          intro q hq
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
            (show (σ1.store.viewE? q).isSome = true from LiveE.ext (ConLecheX86.Model.Store.Ext.trans hext hext1) (hpls q hq))
          exact ConLecheX86.Link.decodeE_isSome_of_view hrep1.1.wf hv
      case htop2 => exact Nat.le_trans (Nat.le_trans hφ1 hφ) hφt
      case hneed2 => show lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
      case hracc2 =>
        have h' : rt.toNat ≤ rt1.toNat := hrt1
        exact ConLecheX86.Prove.F11.IbRoomAcc.mono hra (by show rt0.toNat ≤ rt1.toNat; omega) hroom1.le2
      case harea2 => exact harea'
      case hal2 => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
      case hdf2 => first | rfl | exact hdf
      case hend2 =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · exact ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.end_R (by xent) hm'
      case hret2 =>
        intro s2 v2 σ2 x2 φ2 rt2 hM2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2 henv2
        delta IAt
        dsimp only
        have hv2 : v2 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep2.1.wf2 hres2.2
        have hdA4 : (dA + s.regs.r13.toBitVec * 4#64).toNat = dA.toNat + 4 * j := by
          rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h13]; omega
        have hsplit4 : memRegion (dA + BitVec.ofNat 64 (4 * j)) (4 * (M.nPc - j)) =
            memRegion (dA + s.regs.r13.toBitVec * 4#64) 4 ∗
              memRegion (dA + BitVec.ofNat 64 (4 * (j + 1))) (4 * (M.nPc - (j + 1))) := by
          rw [show 4 * (M.nPc - j) = 4 + 4 * (M.nPc - (j + 1)) by omega, memRegion_split _ 4 _ (by omega)]
          have e1 : dA + BitVec.ofNat 64 (4 * j) = dA + s.regs.r13.toBitVec * 4#64 :=
            BitVec.eq_of_toNat_eq (by rw [hdA4, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          have e2 : dA + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 4 = dA + BitVec.ofNat 64 (4 * (j + 1)) := by
            rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 4 * j + 4 = 4 * (j + 1) by omega]
          rw [e2, e1]
        rw [hsplit4]
        have hwd : WrOK (dA + s.regs.r13.toBitVec * 4#64) 4 := by
          refine WrOK.within hW ?_
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega), hdA4]; omega
        refine ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.wpS_four (A := dA + s.regs.r13.toBitVec * 4#64) (F := ?F4) (by xent) (fun v0 => ?_)
        xrun hk
        have hr2 : s2.regs.rax.toBitVec.toNat = v2 := hres2.1
        have hz : (BitVec.setWidth 32 s2.regs.rax.toBitVec).toNat = v2 := by
          rw [ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.trunc32 _ (by rw [hr2]; exact hv2)]; exact hr2
        dsimp only at hM1 hM2 hgeo1 hgeo2 hext1 hext2 hφ1 hext2_pk hφ2 hrt1 hrt2
        have hrt1' : rt.toNat ≤ rt1.toNat := hrt1
        have hrt2' : rt1.toNat ≤ rt2.toNat := hrt2
        have hrtl := rt.isLt
        have hx12 : σ.store.Ext σ2.store := ConLecheX86.Model.Store.Ext.trans hext1 hext2
        have hx12_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)
        have hvsl2 : ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.VsLive σ2 g.vs := fun s hs => ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.keyLive_ext hx12 (hvsl s hs)
        have hwsl2 : ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.WsLive σ2 (ws ++ [BitVec.setWidth 32 s2.regs.rax.toBitVec]) := by
          intro w hw
          rcases List.mem_append.1 hw with hw | hw
          · exact LiveE.ext hx12 (hwsl w hw)
          · rw [List.mem_singleton] at hw; subst hw; rw [hz]; exact hres2.2
        have hjAn : (dA + BitVec.ofNat 64 (4 * M.nPc)).toNat = dA.toNat + 4 * M.nPc := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have e3 : dA + BitVec.ofNat 64 (4 * ws.length) = dA + s.regs.r13.toBitVec * 4#64 :=
          BitVec.eq_of_toNat_eq (by rw [hdA4, BitVec.toNat_add, BitVec.toNat_ofNat, hwl]; omega)
        xcut (.ds ⟨g, M, [w0, w1, w2, w3, w4, w5, w6, w7], dA, j + 1, σ2, x2, φ2, rt2,
          ws ++ [BitVec.setWidth 32 s2.regs.rax.toBitVec]⟩)
        · refine ⟨⟨htsp, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, hrbx, hrbp, hMi, hmemb, hok,
            hrdx, h12, ?_, (by dsimp only; omega), (by dsimp only; simp only [List.length_append,
            List.length_singleton, hwl]), hdone, hvl, hdal, ?_, hrep2, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1 hgeo2),
            hka2, ConLecheX86.Model.Store.Ext.trans hext (ConLecheX86.Model.Store.Ext.trans hext1 hext2), (by dsimp only; omega), (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext (ConLecheX86.Model.Store.Ext.trans hext1 hext2) hext_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)), hdA1, (by dsimp only; omega),
            hroom2, hnc, hvsl2, hwsl2, ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.DasOK.mono hdas (show rt.toNat ≤ rt2.toNat by omega),
            henv2.trans (henv1.trans henv)⟩
          · first | rfl | exact hdf
          · show (s.regs.r13.toBitVec + 1#64).toNat = j + 1
            rw [BitVec.toNat_add, h13, BitVec.toNat_ofNat]; omega
          · dsimp only
            rw [List.map_append, List.map_singleton, hz]
            exact DoneD.step hjd hdd hM1 hM2
        · show m ⊨ _
          simp only [jA] at hm
          simp only [DsMem, Frame, ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.KeyPart, jA, tmDs, List.getD_cons_succ, List.getD_cons_zero,
            pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd,
            ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.ibList_snoc]
          rw [e3, ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.junk3 (dA + BitVec.ofNat 64 (4 * M.nPc)) rt rt1 rt2 (by omega) hrt1' hrt2']
          xsep hm
        · show (2 ^ 32 + 1) * (ms.length - g.i - 1) + (M.nPc - (j + 1)) + 1 <
            (2 ^ 32 + 1) * (ms.length - g.i - 1) + (M.nPc - j) + 1
          omega
  ·
    have hge := ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.ult_false hnpc (by assumption)
    have hjn : j = M.nPc := by omega
    subst hjn
    have hlt : g.vs.length < ms.length := by omega
    have hG9 : msSeedRO msA (List.take g.i ms) ∗ TmajSeedRO s.regs.rbx.toBitVec M ⊢
        msSeedRO msA (List.take (g.i + 1) ms) := by
      rw [List.take_succ_eq_append_getElem hil, hMeq, ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.msSeedRO_append, List.length_take,
        Nat.min_eq_left (Nat.le_of_lt hil), ← hrbx, ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.msSeedRO_cons,
        show msSeedRO (s.regs.rbx.toBitVec + 64#64) ([] : List TargetMajor) = emp from rfl, sepConj_emp]
      first | done | exact Entails.refl _
    have hcl : (s.regs.rbx.toBitVec ↦₆₄ᵣ* tm) ∗ HsRO (tmDs tm) M.ds ⊢ TmajSeedRO s.regs.rbx.toBitVec M := by
      rw [← ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.tsRest_none tm hmemb]; exact ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.tseed_close hok hrdx
    have hG9' : msSeedRO msA (List.take g.i ms) ∗ (s.regs.rbx.toBitVec ↦₆₄ᵣ* tm) ∗ HsRO (tmDs tm) M.ds ⊢
        msSeedRO msA (List.take (g.i + 1) ms) :=
      SepProp.entails_trans (sepConj_mono_right hcl) hG9
    have hMm : M ∈ ms := by rw [← hMeq]; exact List.getElem_mem hil
    have hkl : ConLecheX86.Prove.F11.NestN.KeyLive σ.store ⟨M.ind, M.lvls, ws.map BitVec.toNat⟩ := by
      obtain ⟨⟨w, hw⟩, hls⟩ := hindl M hMm hmemb
      refine ⟨⟨w, ConLecheX86.Prove.F11.G4.P3.ClassesNfsProof.node?_ext hext hw⟩, ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.lsLen_ext' hext hls, ?_⟩
      intro d hd
      obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hd
      exact hwsl w' hw'
    have hvsl' : ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.VsLive σ (g.vs ++ [((⟨M.ind, M.lvls, ws.map BitVec.toNat⟩ : NestKey), M.nPc)]) := by
      intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · exact hvsl s hs
      · rw [List.mem_singleton] at hs; subst hs; exact hkl
    have hdas' : ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.DasOK rt0 rt (g.vs ++ [((⟨M.ind, M.lvls, ws.map BitVec.toNat⟩ : NestKey), M.nPc)])
        (g.dAs ++ [dA]) := by
      intro p hp
      rcases ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.mem_zip_snoc hdal.symm hp with hp | hp
      · exact hdas p hp
      · subst hp
        refine ⟨show rt0.toNat ≤ dA.toNat by omega, ?_⟩
        show dA.toNat + 4 * (ws.map BitVec.toNat).length ≤ rt.toNat
        rw [List.length_map, hwl]; omega
    have hG16 := ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.key_made s.regs.r12.toBitVec dA M ws hind hlvs hnpc hwl
    have hjA : (dA + BitVec.ofNat 64 (4 * M.nPc)).toNat ≤ rt.toNat := by
      have := rt.isLt
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hG3 := ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.gaps_close (seedsEnd rt0 ms.length) dA rt g.vs g.dAs
      ((⟨M.ind, M.lvls, ws.map BitVec.toNat⟩ : NestKey), M.nPc) M.nPc (by simp only [List.length_map]; omega)
      hdal hjA
    refine ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.wpS_ent (ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.seeded_ent hG9' hG16 hG3) ?_
    have hw0 : WrOK rt0 8 := by have := hW.sub 0 8 (by omega); simpa using this
    simp only [Frame]
    xrun hk
    xcut (.major ⟨g.i + 1, σ, x, φ, rt, g.vs ++ [((⟨M.ind, M.lvls, ws.map BitVec.toNat⟩ : NestKey), M.nPc)],
      g.dAs ++ [dA]⟩)
    · unfold MajRegs Base
      dsimp only
      have hdd' : DoneD T.I ctx holes M.ds g.σ M.ds.length σ (ws.map BitVec.toNat) := by rw [hnds]; exact hdd
      refine ⟨⟨?_, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, ?_, ?_, by omega, ?_,
        ConLecheX86.F2.Prove.F11.G2.IdxSorts.Done.step hil (by rw [hMeq]; exact hmemb) hdone (by rw [hMeq]; exact nso_of (DoneD.last hdd')),
        by simp only [List.length_append, List.length_singleton]; omega,
        by simp only [List.length_append, List.length_singleton, hdal], hrep, hgeo, hka, hext, hφ, hext_pk, by omega, hroom,
        hnc, hvsl', hdas', henv⟩
      · exact htsp
      · first | rfl | exact hdf
      · show s.regs.rbx.toBitVec + 64#64 = msA + BitVec.ofNat 64 (64 * (g.i + 1))
        rw [hrbx, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · show (s.regs.rbp.toBitVec - 1#64).toNat = ms.length - (g.i + 1)
        rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := s.regs.rbp.toBitVec.isLt; omega
      · show s.regs.r12.toBitVec + 24#64 = rt0 + 8#64 + BitVec.ofNat 64 (24 * (g.vs ++ [_]).length)
        rw [h12, List.length_append, List.length_singleton, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · simp only [MajMem, Frame]
      rw [ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.seedsMade_append _ _ _ _ _ hdal, ← h12, List.length_append, List.length_singleton,
        show ms.length - (g.vs.length + 1) = ms.length - g.vs.length - 1 by omega, ← BitVec.ofNat_add_ofNat]
      xsep hm
    · omega

end ConLecheX86.F2.Prove.F11.G4.P3.ClassSeedsProof
