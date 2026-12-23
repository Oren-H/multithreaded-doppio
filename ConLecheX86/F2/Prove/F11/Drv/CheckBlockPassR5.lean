import ConLecheX86.Prove.F11.Drv.CheckBlockPassR5
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockPass
import ConLecheX86.F2.Prove.F11.Drv.PassNestLive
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
import ConLecheX86.F2.Prove.F11.Nest.Keeps158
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

open Kraken.X64.Parser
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
open ConLecheX86.Prove.F11.Drv.PassShape (HdrCopy copy_getD copy_lo copy_hi)

variable [XHost]

namespace R5
open_if_ns ConLecheX86.Prove.F11.Drv.Pass.R5

/-- The NCTX's words 0-10 at `cw` are read-only. -/
theorem roPlain_body (C : BitVec 64) (ctx : NestCtx) (nh : List Handle) (cw : List (BitVec 64)) :
    ROPlain (NctxBody C ctx nh cw) :=
  (ROPlain.pointsToWords64RO _ _).sepConj
    ((roPlain_hs _ _).sepConj ((roPlain_lps _ _).sepConj ((roPlain_hs _ _).sepConj ((roPlain_hs _ _).sepConj
      ((roPlain_hs _ _).sepConj (roPlain_hs _ _))))))

omit [XHost] in
theorem nctx_fields {σ : Type} [IndCtx σ] {p : BlockShape} {s s' : σ} {ctx : NestCtx} {holes : List Handle}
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

/-- What the positivity check is handed of `Reg5`'s own cells: a packed copy of the NCTX's words, the state words
and `NC_KFLAT` (any value). -/
theorem own5 (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64))
    (hf : NctxP C ctx holes cw) (X : SepProp) :
    NctxBody C ctx holes cw ∗ Nest.NsCells C ({} : NestState) ∗ ((C + 120#64) ↦₆₄ 0#64) ∗ X ⊢
      Nest.NctxFix C ctx holes ∗ (Nest.NsCells C ({} : NestState) ∗ ∃∗ w : BitVec 64, ((C + 120#64) ↦₆₄ w)) ∗
        NctxBody C ctx holes cw ∗ X := by
  refine SepProp.entails_trans (sepConj_mono_left (Lend.dup (roPlain_body C ctx holes cw))) ?_
  have hp : NctxBody C ctx holes cw ⊢ Nest.NctxFix C ctx holes := by
    rw [nctxFix_eq]
    exact SepProp.entails_trans (pure_intro hf)
      (sepExists_intro (P := fun cw => ⌜NctxP C ctx holes cw⌝ ∗ NctxBody C ctx holes cw) cw)
  have hw : ((C + 120#64) ↦₆₄ 0#64) ⊢ ∃∗ w : BitVec 64, ((C + 120#64) ↦₆₄ w) :=
    sepExists_intro (P := fun w => ((C + 120#64) ↦₆₄ w)) 0#64
  refine SepProp.entails_trans (sepConj_mono_left (sepConj_mono_left hp)) ?_
  refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hw))) ?_
  xent

variable (T : TierI) in
/-- `CutMem` is monotone in what the later calls need. -/
theorem cut_own {a : IArgs T PassA} {R : SepProp} {ra : Int64} {t s : MachineData} {g : KS T} {Rn : RO}
    {Sp O O' l1 l0 : SepProp} (h : O ⊢ O') :
    CutMem T a R ra t s g Rn Sp O l1 l0 ⊢ CutMem T a R ra t s g Rn Sp O' l1 l0 := by
  delta CutMem
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left h)))))

variable (T : TierI) in
/-- A read-only copy of a record of the entry's chunks. -/
theorem cut_take1 {a : IArgs T PassA} {R : SepProp} {ra : Int64} {t s : MachineData} {g : KS T} {Rn : RO}
    {Sp O l1 l0 : SepProp} {a2 : BitVec 64} {w2 : List (BitVec 64)} (h2 : InRO a.a.R a2 w2) :
    CutMem T a R ra t s g Rn Sp O l1 l0 ⊢ (a2 ↦₆₄ᵣ* w2) ∗ CutMem T a R ra t s g Rn Sp O l1 l0 := by
  delta CutMem
  refine SepProp.entails_trans
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left
      (ro_take h2)))))) ?_
  xent

end R5

variable (T : TierI)
variable {L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V}

open R5 in
/-- **Region 5**: `movq %rax, %r12; movq %rbp, %rdi; movq %rbx, %rsi; callq ib_check_positivity`. -/
theorem r5 {k : Nat} (hk : XInfixAt code k) (FA : FlagsView) (nd np : Nat) (hnp : 48 + np ≤ nd)
    (hpo : (ConLecheX86.F2.Prove.F11.NestN.Nctx.posC T np).Meets 0 (Kraken.Labels.label! "ib_check_positivity"))
    (a : IArgs T PassA) (R : SepProp) (ra : Int64) (t : MachineData) (h6 : Reg6 T L FA nd k a R ra t) :
    Reg5 T L FA nd k a R ra t := by
  intro s g fe1 p1 σ1 σ2 σ3 r1 hdr0 hdr1 C ctx holes cw rt2 rt3 x rd ms E0 hrc hbx hbp hok hf4 hf hcls hlive hcv hkE
  obtain ⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩ := id hrc
  obtain ⟨⟨-, -, ⟨hpa, hPS⟩, -, hφt, hlim, hneed, -⟩, hrbP⟩ := id hargs
  obtain ⟨-, hra, ⟨hRacc, hbacc⟩, harea⟩ := id hacc
  obtain ⟨hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ := id hok
  obtain ⟨hio, h2, hnc, hrt2, -⟩ := id hf4
  obtain ⟨h1, hr1, hroa, hin0, hl0, hcp, hco, hSR, hFA1⟩ := id hio
  obtain ⟨hM3, hCrt, hC128, hnsa, hwr, hholes, hpar, hlvls, hnk, hwf3⟩ := id hnc
  obtain ⟨-, -, -, -, -, -, -, -, hext34, hM4, hres4⟩ := id hcls
  obtain ⟨sr, ip, hp1⟩ := @ConLecheX86.F2.Prove.F11.Drv.PassModel.inds_shape RState T.I _ _ _ _ _ _ _ _ h1
  obtain ⟨lv, hdrG, mwG, cwG, rwG, hG, hPL⟩ := hPS.1.2.1
  have hG0 : hdrG = hdr0 := hco _ _ _ hG.hdrIn hin0 (by rw [hG.hlen, hl0]; rfl)
  subst hG0
  obtain ⟨⟨hdrE, hinE, hshE, -⟩, htopb, hbw⟩ := hpa.2.2.2.2
  have hE0 : hdrE = hdrG := hco _ _ _ hinE hG.hdrIn (by rw [hshE.1, hG.hlen]; rfl)
  subst hE0
  obtain ⟨hnP', hsort, hlps, hnms⟩ := @ConLecheX86.F2.Prove.F11.Drv.Pass.R5.nctx_fields RState T.I _ _ _ _ _ hM3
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
  have e7 : shCtors hdr1 = shCtors hdrE := copy_getD hcp (by decide) (by decide)
  have hcwIn : InRO a.a.R (shCtors hdr1) cwG := by rw [e7]; exact hG.cwIn
  have hcsrep : CsRep p1.memberCtors.flatten cwG := by subst hp1; exact hG.cs
  have hcslps : CsLps a.a.b.LpsL p1.memberCtors.flatten cwG := by
    subst hp1; exact fun j hj => (hG.csLps j hj).1
  have hcsrd : RdOK (shCtors hdr1) (8 * cwG.length) := roAcc_rd hRacc hcwIn
  have hin1 : InRO (R1 T a r1 hdr1) r1 hdr1 := ⟨(r1, hdr1), List.mem_cons_self .., 0, by simp, by simp, by simp⟩
  have hsh1 : G2.ShapeHdr (R1 T a r1 hdr1) a.a.b p1 hdr1 := by
    subst hp1; exact shapeHdr_copy (fun c hc => List.mem_append_right _ hc) hshE hcp
  have hnc1 : (hi32 hdr1 0).toNat = p1.memberCtors.flatten.length := by
    rw [copy_hi hcp (by decide) (by decide)]
    have := hG.nc
    unfold ShNC at this
    rw [this]
    subst hp1
    exact numCtorsOf_eq _
  have hwf4 : g.σ.store.WF := hrep.1.wf
  have key :
      wpS (b0.drop 21) (fun s' => Runs (Host.addrOf (k + List.length b0)) s' (Tg T L FA nd a R ra t))
        (fun a' s' => Runs a' s' (Tg T L FA nd a R ra t)) s
        (SepProp.Satisfies ((shCtors hdr1 ↦₆₄ᵣ* cwG) ∗
          CutMem T a R ra t s g [(r1, hdr1)] (SpN T a C rt3)
            (Nest.NctxFix C ctx holes ∗ (Nest.NsCells C ({} : NestState) ∗ ∃∗ w : BitVec 64, ((C + 120#64) ↦₆₄ w)) ∗
              NctxBody C ctx holes cw ∗ G4.P4.cbcOutE E0 x (rd, ms) s rt3 g.rt)
            (memRegion (s.regs.rsp.toBitVec + 8#64) 8) (memRegion s.regs.rsp.toBitVec 8))) := by
    subst hbx
    subst hbp
    delta CutMem Fr ConLecheX86.F2.Prove.F11.Drv.Pass.KS.cells
    simp only [ROCells, sepConj_emp, emp_sepConj]
    simp only [b0, List.drop_succ_cons, List.drop_zero]
    xrun hk
    refine F2.Prove.F11.wpS_callKWC (T := T) (F := ?F5) (by xtgt) hpo
      (⟨a.S, a.B, fe1, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
        ⟨a.a.mode, R1 T a s.regs.rbx.toBitVec hdr1, a.a.b, s.regs.rbx.toBitVec, p1, shCtors hdr1,
          s.regs.rbp.toBitVec, ctx, holes⟩⟩ : IArgs T ConLecheX86.F2.Prove.F11.NestN.Nctx.PsA)
      ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case hmem =>
      refine SepProp.entails_trans (sepConj_mono_left (cs_pack hcsrep hcslps hcsrd)) ?_
      delta IAt ConLecheX86.F2.Prove.F11.NestN.Nctx.posSig R1
      dsimp only
      rw [ROCells_append]
      simp only [ROCells, sepConj_emp]
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      refine ⟨rfl, rfl, ⟨hdr1, hin1, hsh1, rfl, hnc1⟩, hlive, ⟨fun c hc => ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨cs, hcs, hc'⟩ := List.mem_flatten.mp hc
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hcs
        have h := (hlive.1 m hm).2.2 c hc'
        exact ⟨h.1.2, h.2.2⟩
      · exact Leaf.LiveLs.ext hext34 hlvls
      · rw [hsort]; exact hlive.2.1
      · rw [hlps]; exact hlive.2.2
      · exact fun d hd => LiveE.ext hext34 (hpar d hd)
      · refine ⟨Nat.zero_le _, fun n hn => ?_, Leaf.LiveLs.ext hext34 hlvls, fun d hd => ?_, by simp⟩
        · simp only [hnms, BlockShape.memberNames, List.mem_map] at hn
          obtain ⟨m, hm, rfl⟩ := hn
          exact (hlive.1 m hm).1.2.1
        · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
            (show (g.σ.store.viewE? d).isSome = true from LiveE.ext hext34 (hpar d hd))
          exact ConLecheX86.Link.decodeE_isSome_of_view hwf4 hv
      · intro h hh
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
          (show (g.σ.store.viewE? h).isSome = true from LiveE.ext hext34 (hholes h hh))
        exact ConLecheX86.Link.decodeE_isSome_of_view hwf4 hv
    case hrep => exact hrep
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + (48 + np) + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hroom => exact hroom
    case hw => exact ⟨hrbP.1, Nest.NsRoomOK.of_empty rfl _⟩
    case hacc => exact hka
    case hracc => exact hra.mono hrt hroom.le2
    case hxacc => exact ⟨ROAcc_append hroa hRacc, hbacc, htopb, hbw, hnsa, hwr⟩
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (pc_end T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · iterate 11 apply any_absorb
        exact hm'
    case hret =>
      intro s1 v σ5 x5 φ5 rt5 hM5 hres5 hrep5 hgeo5 hka5 hext5 hφ5 hext5_pk hrt5 hroom5 hx5
      intro m hm
      obtain ⟨outs, nsF2⟩ := v
      delta IAt ConLecheX86.F2.Prove.F11.NestN.Nctx.posSig at hm
      dsimp only at hm
      simp only [sepConj_assoc, sepConj_pure_left_comm] at hm
      obtain ⟨hroomN, hm⟩ := sat_pure_front hm
      refine h6 _ ⟨σ5, x5, φ5, rt5⟩ fe1 p1 σ1 σ2 σ3 g.σ s.regs.rbx.toBitVec _ hdr1 s.regs.rbp.toBitVec ctx holes
        cw rt2 rt3 x rd ms s g.rt outs nsF2 rt5 E0 ?rc ?bx ?bp ?r12 ?ax ?ok hf4 hf hcls ?pos ?lv ?nf hcv
        (hkE.trans (Nest.EnvPfxKeep.of_eq (congrArg L.img hx5))) m ?mem
      case rc => exact ⟨htsp, h14, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩
      case bx => rfl
      case bp => rfl
      case r12 => rfl
      case ax => exact hres5
      case ok =>
        exact ⟨hrep5, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo5, hka5, ConLecheX86.Model.Store.Ext.trans hext hext5, Nat.le_trans hφ5 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext5 hext_pk hext5_pk),
          Nat.le_trans hrt hrt5, hroom5⟩
      case pos => exact ⟨hM5, hrt5, hrt, hext5, hroomN⟩
      case lv => exact G2.Ctors.ShapeLive.ext hext5 hlive
      case nf =>
        intro hL
        refine pass_posTail_live T hL hM5 hrep hrep5.1.wf (Leaf.LiveLs.ext hext34 hlvls) fun cs hcs c hc => ?_
        obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hcs
        exact ((hlive.1 m' hm').2.2 c hc).2.1
      case mem =>
        delta CutMem Fr ConLecheX86.F2.Prove.F11.Drv.Pass.KS.cells Keep
        simp only [ROCells, sepConj_emp, emp_sepConj]
        dsimp only [afterCall]
        refine any_frame (A := anyHeap ∗ Nest.NctxFix s.regs.rbp.toBitVec ctx holes ∗
          CsRO (shCtors hdr1) p1.memberCtors.flatten a.a.b.LpsL) ?_
        delta R1 at hm
        rw [ROCells_append] at hm
        simp only [ROCells, sepConj_emp] at hm
        xsep hm
  intro m hm
  have hm1 := SepProp.Satisfies.mono (SepProp.entails_trans (ConLecheX86.F2.Prove.F11.Drv.Pass.R5.cut_own T (ConLecheX86.F2.Prove.F11.Drv.Pass.R5.own5 C ctx holes cw hf _))
    (ConLecheX86.F2.Prove.F11.Drv.Pass.R5.cut_take1 T hcwIn)) hm
  refine key m ?_
  simp only [CutMem] at hm1 ⊢
  xsep hm1

end ConLecheX86.F2.Prove.F11.Drv.Pass
