import ConLecheX86.Prove.F11.Drv.CheckBlockPassR7
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockPass
import ConLecheX86.F2.Prove.F11.Drv.PassNestLive
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR7Room
import ConLecheX86.F2.Prove.F11.Nest.Keeps158
import ConLecheX86.F2.Pilot.NatAdd
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.IndInstPremises
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsSpec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockPassModel
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.PassMonoPL
import ConLecheX86.F2.Prove.F11.Drv.PassSpecE
import ConLecheX86.F2.Prove.F11.Drv.PushersSpec
import ConLecheX86.F2.Prove.F11.EnvKeepRead
import ConLecheX86.F2.Prove.F11.ExtKeep.Base
import ConLecheX86.F2.Prove.F11.ExtKeep.EnvDecOK
import ConLecheX86.F2.Prove.F11.ExtKeep.Tier
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Ctors
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4.P3SpecSF
import ConLecheX86.F2.Prove.F11.G4.P4BlockSpec
import ConLecheX86.F2.Prove.F11.G4.P4BlockSpecX
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.EFormWeaken
import ConLecheX86.F2.Prove.F11.Nest.EFormX
import ConLecheX86.F2.Prove.F11.NestN.NctxForms
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.RoomLend
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierLendW
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.TierXW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.LpsEq
import ConLecheX86.F2.Prove.F9.LpsHas
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.PutView
import ConLecheX86.F2.Prove.Kept.XGet
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv.Pass
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.Pass

open_if_ns ConLecheX86.F2.Prove.F11.Drv
open ConLecheX86.Prove.F11.Drv.CheckBlockPassCode

variable [XHost] (T : TierI)
variable {L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V}

omit [XHost] in
theorem nctx_fields7 {σ : Type} [IndCtx σ] {p : BlockShape} {s s' : σ} {ctx : NestCtx} {holes : List Handle}
    (h : blockNestCtxMkF2 p s = .ok ((ctx, holes), s')) :
    ctx.nP = p.nP ∧ ctx.sort = p.resSort ∧ ctx.lps = p.lps ∧ ctx.names = p.memberNames := by
  unfold blockNestCtxMkF2 at h
  cases hf : p.formers with
  | nil => simp only [hf] at h; exact nomatch h
  | cons c rest =>
    simp only [hf] at h
    obtain ⟨_, _, -, h⟩ := PassModel.bind_ok h
    obtain ⟨_, _, -, h⟩ := PassModel.bind_ok h
    obtain ⟨c1, _, hc, h⟩ := PassModel.bind_ok h
    obtain ⟨_, _, -, h⟩ := PassModel.bind_ok h
    obtain ⟨_, _, -, h⟩ := PassModel.bind_ok h
    simp only [Pure.pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, -⟩, -⟩ := h
    unfold BlockShape.nestCtxMkF2 at hc
    obtain ⟨_, _, -, hc⟩ := PassModel.bind_ok hc
    simp only [Pure.pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, -⟩ := hc
    exact ⟨rfl, rfl, rfl, rfl⟩

omit [XHost] in
/-- `classSeeds` makes at most one seed per class (one per OUTSIDE class, in order). -/
theorem classSeeds_length {σ : Type} [IndCtx σ] (ctx : NestCtx) (holes : List Handle) :
    ∀ (ms : List TargetMajor) (st st' : σ) (seeds : List (NestKey × Nat)),
      classSeedsF2 ctx holes ms st = .ok (seeds, st') → seeds.length ≤ ms.length
  | [], st, st', seeds, h => by
    simp only [classSeedsF2, Pure.pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp
  | m :: ms, st, st', seeds, h => by
    simp only [classSeedsF2] at h
    rcases hm : m.member with _ | _
    · simp only [hm] at h
      obtain ⟨sd, s1, -, h⟩ := PassModel.bind_ok h
      obtain ⟨rest, s2, hr, h⟩ := PassModel.bind_ok h
      simp only [Pure.pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      have := classSeeds_length ctx holes ms s1 s2 rest hr
      simp only [List.length_cons]; omega
    · simp only [hm] at h
      have := classSeeds_length ctx holes ms st st' seeds h
      simp only [List.length_cons]; omega

/-! ## The NCTX: one copy for the call -/

/-- `NctxBody` is read-only. -/
theorem nctxBody_ro (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64)) :
    ROPlain (NctxBody C ctx holes cw) :=
  (ROPlain.pointsToWords64RO _ _).sepConj ((NestSt.RO.hsRO _ _).sepConj ((NestSt.RO.lpsRO _ _).sepConj
    ((NestSt.RO.hsRO _ _).sepConj ((NestSt.RO.hsRO _ _).sepConj ((NestSt.RO.hsRO _ _).sepConj
      (NestSt.RO.hsRO _ _))))))

/-- **The NCTX's cells, kept, and a copy folded to `NctxFix`** (the callee's form). -/
theorem nctxBody_dup {C : BitVec 64} {ctx : NestCtx} {holes : List Handle} {cw : List (BitVec 64)}
    (hp : NctxP C ctx holes cw) : NctxBody C ctx holes cw ⊢ NctxBody C ctx holes cw ∗ Nest.NctxFix C ctx holes := by
  refine SepProp.entails_trans (Lend.dup (nctxBody_ro C ctx holes cw)) (sepConj_mono_right ?_)
  intro h hh
  rw [nctxFix_eq, holds_sepExists_iff]
  refine ⟨cw, ?_⟩
  rw [pure_sepConj]
  exact ⟨hp, hh⟩

/-! ## Region 7 -/

/-- **Region 7**: `movq %rbp, %rdi; movq %rax, %rsi;
callq ib_nest_seeds`. -/
theorem r7 {k : Nat} (hk : XInfixAt code k) (FA : FlagsView) (nd : Nat)
    (hsd : (F2.Prove.F11.Nest.seedsKC T).Meets 0 (Kraken.Labels.label! "ib_nest_seeds"))
    (a : IArgs T PassA) (R : SepProp) (ra : Int64) (t : MachineData)
    (h8 : Reg8 T L FA nd k a R ra t) :
    Reg7 T L FA nd k a R ra t := by
  intro s g fe1 p1 σ1 σ2 σ3 σ4 σ5 r1 hdr0 hdr1 C ctx holes cw rt2 rt3 x rd ms s5 rt4 outs nsF2 O Q seeds dAs E0
    hrc hbx hbp h12 hax hok hf4 hnp hcls hpos hcs hext5 hkl hdl hQg hrQ hrD hlt hlive hnf0 hcv hE0
  obtain ⟨htsp, h14, h15, hdf, hkept, hS, hB', ⟨s0, hs0, hargs, hacc⟩, hal⟩ := id hrc
  obtain ⟨⟨-, -, -, -, hφt, hlim, hneed, -⟩, hrbP⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  obtain ⟨hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ := id hok
  obtain ⟨-, -, ⟨hM3, -, -, hnsa, -, -, hpar, hlvls, hnk, -⟩, -⟩ := id hf4
  have hsortL : Leaf.LiveL g.σ.store ctx.sort := by
    rw [(@nctx_fields7 RState T.I _ _ _ _ _ hM3).2.1]; exact hlive.2.1
  obtain ⟨-, -, -, -, hroQ⟩ := id hpos
  have hext3g : σ3.store.Ext g.σ.store :=
    ConLecheX86.Model.Store.Ext.trans hcls.2.2.2.2.2.2.2.2.1 (ConLecheX86.Model.Store.Ext.trans hpos.2.2.2.1 hext5)
  have hwf : g.σ.store.WF := hrep.1.wf
  have hnms : ctx.names = p1.memberNames := (@nctx_fields7 RState T.I _ _ _ _ _ hM3).2.2.2
  have hfv : ConLecheX86.Prove.F11.Replace.FvMapOK g.σ.store (.holeImg ctx [] 0) := by
    refine ⟨Nat.zero_le _, fun n hn => ?_, Leaf.LiveLs.ext hext3g hlvls, fun d hd => ?_, by simp⟩
    · simp only [hnms, BlockShape.memberNames, List.mem_map] at hn
      obtain ⟨m, hm, rfl⟩ := hn
      exact (hlive.1 m hm).1.2.1
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
        (show (g.σ.store.viewE? d).isSome = true from LiveE.ext hext3g (hpar d hd))
      exact ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  have hB : ctx.nP + ctx.names.length < 2 ^ 32 := hnk
  have hC : Nest.NsRoomOK nsF2 g.rt := Nest.NsRoomOK.mono hroQ hQg
  have hrl := s.regs.rsp.toBitVec.isLt
  rw [hs0] at harea hneed
  have hneed' : a.lo.toNat + (64 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := t.regs.rsp.toBitVec.isLt
    omega
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 64) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega]
      at this
  have hSN : seeds.length ≤ ms.length := @classSeeds_length RState T.I ctx holes ms σ5 g.σ seeds hcs
  refine wpS_conseq (M' := SepProp.Satisfies (CutMem T a R ra t s g [(r1, hdr1)] (SpN T a C rt3)
      (Keep E0 C ctx holes cw x rd ms s5 rt3 rt4 Q outs ∗ Nest.NctxFix C ctx holes ∗ Nest.NsCells C nsF2 ∗
        NestN.SeedsRO Q seeds ∗ PassRoom.RoomSpan Q g.rt)
      (memRegion (s.regs.rsp.toBitVec + 8#64) 8)
      (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 (ConLecheX86.F2.Prove.F11.NestN.Nctx.flatCode outs)))) ?_ ?_
  · intro m hm
    have h1 : m ⊨ G4.P4.cbcOutE E0 x (rd, ms) s5 rt3 rt4 ∗
        (((Q ↦₆₄ BitVec.ofNat 64 seeds.length) ∗ G4.P3.ClassSeeds.SeedsMade (Q + 8#64) seeds dAs ∗
          memRegion (Q + 8#64 + BitVec.ofNat 64 (24 * seeds.length)) (24 * (ms.length - seeds.length)) ∗
          G4.P3.ClassSeeds.SeedsGaps (G4.P3.ClassSeeds.seedsEnd Q ms.length) seeds dAs g.rt) ∗
        CutMem T a R ra t s g [(r1, hdr1)] (SpN T a C rt3)
          ((NctxBody C ctx holes cw ∗ RoomBytes rt4 (Q.toNat - rt4.toNat) ∗
            ((C + 120#64) ↦₆₄ BitVec.ofNat 64 (ConLecheX86.F2.Prove.F11.NestN.Nctx.flatCode outs))) ∗ Nest.NsCells C nsF2)
          (memRegion (s.regs.rsp.toBitVec + 8#64) 8)
          (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 (ConLecheX86.F2.Prove.F11.NestN.Nctx.flatCode outs))) := by
      simp only [CutMem, Keep] at hm ⊢
      xsep hm
    have hN : 24 * ms.length < 2 ^ 64 :=
      sat_cbcOut_len (Satisfies.mono (sepConj_mono_left (G4.P4.cbcOutE_cbcOut E0 x (rd, ms) s5 rt3 rt4)) h1)
    have h2 := NestSt.Freezes.sat_mid
      (seeds_freezeR Q g.rt ms.length seeds dAs hdl hrQ hrD hlt hSN hN hQg) h1
    have h3 : m ⊨ NctxBody C ctx holes cw ∗ (G4.P4.cbcOutE E0 x (rd, ms) s5 rt3 rt4 ∗ NestN.SeedsRO Q seeds ∗
        anyHeap ∗ PassRoom.RoomSpan Q g.rt ∗
        CutMem T a R ra t s g [(r1, hdr1)] (SpN T a C rt3)
          ((RoomBytes rt4 (Q.toNat - rt4.toNat) ∗
            ((C + 120#64) ↦₆₄ BitVec.ofNat 64 (ConLecheX86.F2.Prove.F11.NestN.Nctx.flatCode outs))) ∗ Nest.NsCells C nsF2)
          (memRegion (s.regs.rsp.toBitVec + 8#64) 8)
          (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 (ConLecheX86.F2.Prove.F11.NestN.Nctx.flatCode outs))) := by
      simp only [CutMem] at h2 ⊢
      xsep h2
    have h4 := Satisfies.mono (sepConj_mono_left (nctxBody_dup hnp)) h3
    simp only [CutMem, Keep] at h4 ⊢
    refine any_absorb (A := anyHeap) ?_
    xsep h4
  subst hbp hax
  delta CutMem Fr ConLecheX86.F2.Prove.F11.Drv.Pass.KS.cells Keep
  simp only [ROCells, sepConj_emp]
  simp only [b0, List.drop_succ_cons, List.drop_zero]
  xrun hk
  refine F2.Prove.F11.wpS_callKWC _ (F := ?F7) (by xtgt) hsd
    (⟨a.S, a.B, fe1, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
      ⟨a.a.mode, s.regs.rbp.toBitVec, ctx, holes, s.regs.rax.toBitVec, seeds, nsF2⟩⟩ : IArgs T NestN.SdA)
    ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem =>
    delta IAt NestN.seedsSig
    dsimp only
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB'
  case hregs => exact ⟨rfl, rfl, hkl, hB, hsortL, hfv⟩
  case hrep => exact hrep
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hroom => exact hroom
  case hw => exact ⟨hrbP.1, hC⟩
  case hacc => exact hka
  case hracc => exact hra.mono hrt hroom.le2
  case hxacc => exact hnsa
  case harea => exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (pc_end T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · iterate 13 apply any_absorb
      exact hm'
  case hret =>
    intro s1 v σ7 x7 φ7 rt7 hM7 hres7 hrep7 hgeo7 hka7 hext7 hφ7 hext7_pk hrt7 hroom7 hx7
    intro m hm
    delta IAt NestN.seedsSig at hm
    dsimp only at hm
    simp only [Nest.nsOutR, sepConj_assoc, sepConj_pure_left_comm] at hm
    obtain ⟨hroomV, hm⟩ := sat_pure_front hm
    refine h8 _ ⟨σ7, x7, φ7, rt7⟩ fe1 p1 σ1 σ2 σ3 σ4 σ5 g.σ r1 hdr0 hdr1 s.regs.rbp.toBitVec ctx holes cw rt2 rt3
      x rd ms s5 rt4 outs nsF2 O s.regs.rax.toBitVec seeds v E0
      ?rc ?bx ?bp ?r12 ?ok hf4 hnp hcls hpos hcs hkl hM7 (ConLecheX86.Model.Store.Ext.trans hext5 hext7) hroomV (Nat.le_trans hQg hrt7) ?lv
      ?nf hcv (hE0.trans (Nest.EnvPfxKeep.of_eq (congrArg L.img hx7))) m ?mem
    case rc => exact ⟨htsp, h14, h15, rfl, hkept, hS, hB', ⟨s0, hs0, hargs, hacc⟩, hal⟩
    case bx => exact hbx
    case bp => rfl
    case r12 => exact h12
    case ok =>
      exact ⟨hrep7, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo7, hka7, ConLecheX86.Model.Store.Ext.trans hext hext7, Nat.le_trans hφ7 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext7 hext_pk hext7_pk),
        Nat.le_trans hrt hrt7, hroom7⟩
    case lv => exact G2.Ctors.ShapeLive.ext hext7 hlive
    case nf => exact fun hL => pass_nestSeeds_live T hL hM7 hrep hrep7.1.wf hkl (hnf0 hL)
    case mem =>
      delta CutMem Fr ConLecheX86.F2.Prove.F11.Drv.Pass.KS.cells Keep SpQ
      simp only [ROCells, sepConj_emp]
      dsimp only [afterCall]
      rw [← PassRoom.roomSpan_join (x := s.regs.rax.toBitVec) (y := g.rt) (z := rt7) hQg hrt7]
      refine any_frame (A := anyHeap ∗ Nest.NctxFix s.regs.rbp.toBitVec ctx holes ∗
        NestN.SeedsRO s.regs.rax.toBitVec seeds) ?_
      xsep hm

end ConLecheX86.F2.Prove.F11.Drv.Pass
