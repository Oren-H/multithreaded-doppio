import ConLecheX86.Prove.F11.Drv.CheckBlockPassR4
import ConLecheX86.F2.Prove.F11.ExtKeep.ClassLiveRunPass
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockPass
import ConLecheX86.F2.Prove.F11.Drv.PassNestLive
import ConLecheX86.Prove.F11.ExtKeep.ClassLiveRun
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
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.PutView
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
open ConLecheX86.Prove.F11.Drv.PassShape (HdrCopy)

variable [XHost]

namespace R4
open_if_ns ConLecheX86.Prove.F11.Drv.Pass.R4

/-- The NCTX's words 0-10 at `cw` are read-only. -/
theorem roPlain_body (C : BitVec 64) (ctx : NestCtx) (nh : List Handle) (cw : List (BitVec 64)) :
    ROPlain (NctxBody C ctx nh cw) :=
  (ROPlain.pointsToWords64RO _ _).sepConj
    ((roPlain_hs _ _).sepConj ((roPlain_lps _ _).sepConj ((roPlain_hs _ _).sepConj ((roPlain_hs _ _).sepConj
      ((roPlain_hs _ _).sepConj (roPlain_hs _ _))))))

omit [XHost] in
/-- `ib_block_nest_ctx`'s model keeps the block's parameter count. -/
theorem nctx_nP {σ : Type} [IndCtx σ] {p : BlockShape} {s s' : σ} {ctx : NestCtx} {holes : List Handle}
    (h : blockNestCtxMkF2 p s = .ok ((ctx, holes), s')) : ctx.nP = p.nP := by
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
    rfl

variable (T : TierI) in
/-- `CutMem` is monotone in what the later calls need. -/
theorem cut_own {a : IArgs T PassA} {R : SepProp} {ra : Int64} {t s : MachineData} {g : KS T} {Rn : RO}
    {Sp O O' l1 l0 : SepProp} (h : O ⊢ O') :
    CutMem T a R ra t s g Rn Sp O l1 l0 ⊢ CutMem T a R ra t s g Rn Sp O' l1 l0 := by
  delta CutMem
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left h)))))

variable (T : TierI) in
/-- Read-only copies of a record of the new chunks and of two records of the entry's chunks. -/
theorem cut_take3 {a : IArgs T PassA} {R : SepProp} {ra : Int64} {t s : MachineData} {g : KS T} {Rn : RO}
    {Sp O l1 l0 : SepProp} {a1 a2 a3 : BitVec 64} {w1 w2 w3 : List (BitVec 64)} (h1 : InRO Rn a1 w1)
    (h2 : InRO a.a.R a2 w2) (h3 : InRO a.a.R a3 w3) :
    CutMem T a R ra t s g Rn Sp O l1 l0 ⊢
      (a1 ↦₆₄ᵣ* w1) ∗ (a2 ↦₆₄ᵣ* w2) ∗ (a3 ↦₆₄ᵣ* w3) ∗ CutMem T a R ra t s g Rn Sp O l1 l0 := by
  delta CutMem
  refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (ro_take h1)))) ?_
  refine SepProp.entails_trans
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left
      (ro_take h2)))))) ?_
  refine SepProp.entails_trans
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left
      (sepConj_mono_left (ro_take h3))))))) ?_
  xent

/-- A copy of the NCTX's words 0-10 at `cw`. -/
theorem nctx_dup (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64)) (O : SepProp) :
    NctxBody C ctx holes cw ∗ O ⊢
      ((C ↦₆₄ᵣ* cw) ∗ HsRO (cw.getD 4 0#64) ctx.params ∗ Jk ctx holes cw) ∗ (NctxBody C ctx holes cw ∗ O) := by
  refine SepProp.entails_trans (sepConj_mono_left (Lend.dup (roPlain_body C ctx holes cw))) ?_
  have hb : NctxBody C ctx holes cw ⊢ (C ↦₆₄ᵣ* cw) ∗ HsRO (cw.getD 4 0#64) ctx.params ∗ Jk ctx holes cw := by
    delta NctxBody Jk
    xent
  refine SepProp.entails_trans (sepConj_mono_left (sepConj_mono_left hb)) ?_
  xent

end R4

variable (T : TierI)
variable {L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V}

open R4 in
/-- **Region 4**: `movq %rax, %rbp` ... `callq ib_check_block_classes` (`rsi` = `NC_PARAMS`, `edx` = `NC_NP`). -/
theorem r4 {k : Nat} (hk : XInfixAt code k) (FA : FlagsView) (nd nk : Nat) (hnk : nk + 144 ≤ nd)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (hcl : (ConLecheX86.F2.Prove.F11.G4.P4.cbcXC T L nk).Meets 0 (Kraken.Labels.label! "ib_check_block_classes"))
    (a : IArgs T PassA) (R : SepProp) (ra : Int64) (t : MachineData) (h5 : Reg5 T L FA nd k a R ra t) :
    Reg4 T L FA nd k a R ra t := by
  intro s g fe1 p1 σ1 σ2 r1 hdr0 hdr1 C ctx holes cw rt2 hrc hbx hax hok hio h2 hnc hf hrt2 hlive hcf
  obtain ⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩ := id hrc
  obtain ⟨⟨-, -, ⟨hpa, hPS⟩, -, hφt, hlim, hneed, -⟩, hrbP⟩ := id hargs
  obtain ⟨-, hra, ⟨hRacc, hbacc⟩, harea⟩ := id hacc
  obtain ⟨hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ := id hok
  obtain ⟨h1, hr1, hroa, hin0, hl0, hcp, hco, hSR, hFA1⟩ := id hio
  obtain ⟨hM3, hCrt, hC128, hnsa, hwr, hholes, hpar, hlvls, -, -⟩ := id hnc
  obtain ⟨sr, ip, hp1⟩ := @ConLecheX86.F2.Prove.F11.Drv.PassModel.inds_shape RState T.I _ _ _ _ _ _ _ _ h1
  obtain ⟨lv, hdrG, mwG, cwG, rwG, hG, hPL⟩ := hPS.1.2.1
  have hG0 : hdrG = hdr0 := hco _ _ _ hG.hdrIn hin0 (by rw [hG.hlen, hl0]; rfl)
  subst hG0
  have hrl := s.regs.rsp.toBitVec.isLt
  rw [hs0] at harea hneed
  have hneed' : a.lo.toNat + (64 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := t.regs.rsp.toBitVec.isLt
    lia
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 64) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  have e6 : G2.shMembers hdr1 = G2.shMembers hdrG := PassShape.copy_getD hcp (by decide) (by decide)
  have e8 : hdr1.getD 8 0#64 = hdrG.getD 8 0#64 := PassShape.copy_getD hcp (by decide) (by decide)
  have hmwIn : InRO a.a.R (G2.shMembers hdr1) mwG := by rw [e6]; exact hG.mwIn
  have hrwIn : InRO a.a.R (shRecs hdr1) rwG := by
    show InRO a.a.R (hdr1.getD 8 0#64) rwG
    rw [e8]; exact hG.rwIn
  have hin1 : InRO [(r1, hdr1)] r1 hdr1 := ⟨(r1, hdr1), List.mem_cons_self .., 0, by simp, by simp, by simp⟩
  have key :
      wpS (b0.drop 16) (fun s' => Runs (Host.addrOf (k + List.length b0)) s' (Tg T L FA nd a R ra t))
        (fun a' s' => Runs a' s' (Tg T L FA nd a R ra t)) s
        (SepProp.Satisfies ((C ↦₆₄ᵣ* cw) ∗ HsRO (cw.getD 4 0#64) ctx.params ∗ (r1 ↦₆₄ᵣ* hdr1) ∗
          (G2.shMembers hdr1 ↦₆₄ᵣ* mwG) ∗ (shRecs hdr1 ↦₆₄ᵣ* rwG) ∗ Jk ctx holes cw ∗
          CutMem T a R ra t s g [(r1, hdr1)] (SpN T a C g.rt)
            (NctxBody C ctx holes cw ∗ Nest.NsCells C ({} : NestState) ∗ ((C + 120#64) ↦₆₄ 0#64))
            (memRegion (s.regs.rsp.toBitVec + 8#64) 8) (memRegion s.regs.rsp.toBitVec 8))) := by
    obtain ⟨hcl11, -, hnp, hpl, -, -, -, -, -, -, -, -, hrdC⟩ := id hf
    have hcl4 : 4 < cw.length := by lia
    have hcl0 : 0 < cw.length := by lia
    have hrd1 : RdOK r1 (8 * hdr1.length) := hroa.1
    have hl1 : hdr1.length = 9 := hcp.1
    have hcb : ∀ t' : MachineData, t'.regs.rdi.toBitVec = s.regs.rbx.toBitVec →
        t'.regs.rsi.toBitVec = cw.getD 4 0#64 → t'.regs.rdx.toBitVec.toNat = ctx.params.length →
        G4.P4.CbA.regs g.σ
          ⟨a.a.mode, p1, lv, s.regs.rbx.toBitVec, hdr1, mwG, rwG, cw.getD 4 0#64, ctx.params, L.img g.x.env⟩ t' := by
      intro t' hdi hsi hdx
      subst hp1
      refine ⟨hdi, hsi, hdx, ⟨hcp.1, ?_, ?_, hcp.2.2.2.1, ?_⟩, ?_, ⟨hG.mlen, ?_⟩, ⟨hG.mlen, ?_⟩, ⟨hG.mlen, ?_⟩,
        ⟨hG.rlen, ?_⟩, ?_, ?_, ?_, hpar, ?_, ?_, hPS.2.2.1⟩
      · show (lo32 hdr1 0).toNat = _
        rw [PassShape.copy_lo hcp (by decide) (by decide)]; exact hG.k
      · show (hi32 hdr1 1).toNat = _
        rw [PassShape.copy_hi hcp (by decide) (by decide)]; exact hG.np
      · show (hi32 hdr1 3).toNat = _
        rw [hcp.2.2.2.2.1]; exact hG.lvls
      · show (lo32 hdr1 1).toNat = _
        rw [PassShape.copy_lo hcp (by decide) (by decide)]; exact hG.nr
      · intro t ht
        have ht' : t < a.a.p.members.length := ht
        rw [(hG.mem t ht').name]
        simp [BlockShape.memberNames, List.getD_eq_getElem?_getD, ht']
      · exact fun t ht => (hG.mem t ht).nidx
      · exact fun t ht => (hG.mem t ht).nctors
      · exact fun j hj => ⟨(hG.recs j hj).type, (hG.recs j hj).mi, (hG.recs j hj).rp⟩
      · exact fun rc hrc => LiveE.ext hext (hPS.1.1.2 rc hrc).1
      · show a.a.p.nP ≤ ctx.params.length
        rw [hpl, @ConLecheX86.F2.Prove.F11.Drv.Pass.R4.nctx_nP RState T.I _ _ _ _ _ hM3]
        exact Nat.le_refl _
      · rw [hpl, ← hnp]; exact (hi32 cw 0).isLt
      · obtain ⟨us, hul, huq, hlv⟩ := hPL
        exact ⟨us, hul, fun q hq => hext.node? (huq q hq), hext.node? hlv⟩
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlive.2.1
        exact ConLecheX86.Link.decodeL_isSome_of_view hrep.1.wf hv
    subst hbx
    subst hax
    delta CutMem Fr ConLecheX86.F2.Prove.F11.Drv.Pass.KS.cells
    simp only [ROCells, sepConj_emp, emp_sepConj]
    simp only [b0, List.drop_succ_cons, List.drop_zero]
    xrun hk
    refine F2.Prove.F11.wpS_callIXE (T := T) (F := ?F4) (by xtgt) hcl
      (⟨a.S, a.B, fe1, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
        ⟨a.a.mode, p1, lv, s.regs.rbx.toBitVec, hdr1, mwG, rwG, cw.getD 4 0#64, ctx.params, L.img g.x.env⟩⟩ :
        IArgs T G4.P4.CbA) ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea
      ?hal ?hdf ?hret ?hend
    case hmem =>
      delta IAt G4.P4.cbcSig
      dsimp only
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      refine hcb _ rfl rfl ?_
      show (BitVec.setWidth 64 (hi32 cw 0)).toNat = _
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), hnp, hpl]
    case hxargs => exact ⟨rfl, ConLecheX86.F2.Prove.F11.RbPos.of_rb hrbP.1 rfl, ConLecheX86.F2.Prove.F11.NoneOpen.of_ext hrbP.2.2 hext⟩
    case hrep => exact hrep
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + (nk + 144) + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hroom => exact hroom
    case hacc => exact hka
    case hracc => exact hra.mono hrt hroom.le2
    case hxacc => exact ⟨hrd1, roAcc_rd hRacc hmwIn, roAcc_rd hRacc hrwIn⟩
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (pc_end T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · iterate 15 apply any_absorb
        exact hm'
    case hret =>
      intro s1 v σ4 x4 φ4 rt4 hM4 hres4 hrep4 hgeo4 hka4 hext4 hφ4 hext4_pk hrt4 hroom4 hxp
      intro m hm
      obtain ⟨rd, ms⟩ := v
      delta IAt G4.P4.cbcSig ConLecheX86.F2.Prove.F11.G4.P4.cbcXOut at hm
      dsimp only at hm
      have hdx : (BitVec.ofNat 64 ctx.params.length).toNat = ctx.params.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
        have : ctx.params.length < 2 ^ 32 := by rw [hpl, ← hnp]; exact (hi32 cw 0).isLt
        lia
      refine h5 _ ⟨σ4, x4, φ4, rt4⟩ fe1 p1 σ1 σ2 g.σ s.regs.rbx.toBitVec hdrG hdr1 s.regs.rax.toBitVec ctx holes
        cw rt2 g.rt ⟨a.a.mode, p1, lv, s.regs.rbx.toBitVec, hdr1, mwG, rwG, cw.getD 4 0#64, ctx.params,
          L.img g.x.env⟩ rd ms (L.img x4.env) ?rc ?bx ?bp ?ok ?f4 hf ?cls ?lv ?cvF2 (Nest.EnvPfxKeep.refl _) m ?mem
      case rc => exact ⟨htsp, h14, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩
      case bx => rfl
      case bp => rfl
      case ok =>
        exact ⟨hrep4, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo4, hka4, ConLecheX86.Model.Store.Ext.trans hext hext4, Nat.le_trans hφ4 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext4 hext_pk hext4_pk),
          Nat.le_trans hrt hrt4, hroom4⟩
      case f4 => exact ⟨hio, h2, hnc, hrt2, hcf⟩
      case cls =>
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨hdrG, cwG, hG⟩,
          ⟨wit s (cw.getD 4 0#64) (BitVec.ofNat 64 ctx.params.length), hcb _ rfl rfl hdx⟩, hext4, hM4, ?_⟩
        exact hres4
      case lv => exact G2.Ctors.ShapeLive.ext hext4 hlive
      case cvF2 =>
        intro hL
        have hE := pass_envDec hL hrep
        have hty : ∀ rc ∈ p1.recs, LiveE g.σ.store rc.cvR.type := fun rc hrc =>
          LiveE.ext hext (hPS.1.1.2 rc (by rw [hp1] at hrc; exact hrc)).1
        exact And.intro
          (ConLecheX86.F2.Prove.F11.ExtKeep.ClassLiveRun.checkBlockClasses_tmLiveG_part259 T hL.1 hrep.1.wf (hext.ctx.trans hrbP.2.2) hE.1 hE.2 hlive hpar hty hM4)
          (ConLecheX86.F2.Prove.F11.ExtKeep.ClassLiveRun.checkBlockClasses_slotLive_part259 T hL.1 hrep.1.wf (hext.ctx.trans hrbP.2.2) hty hM4)
      case mem =>
        delta CutMem Fr ConLecheX86.F2.Prove.F11.Drv.Pass.KS.cells
        simp only [ROCells, sepConj_emp, emp_sepConj]
        dsimp only [afterCall]
        refine any_frame (A := anyHeap ∗ (s.regs.rax.toBitVec ↦₆₄ᵣ* cw) ∗ Jk ctx holes cw ∗
          (s.regs.rbx.toBitVec ↦₆₄ᵣ* hdr1) ∗ (shMembers hdr1 ↦₆₄ᵣ* mwG) ∗ (shRecs hdr1 ↦₆₄ᵣ* rwG) ∗
          HsRO (cw.getD 4 0#64) ctx.params) ?_
        rw [cbcOutE_noMem] at hm
        dsimp only [afterCall] at hm
        xsep hm
  intro m hm
  have hm1 := SepProp.Satisfies.mono (SepProp.entails_trans (ConLecheX86.F2.Prove.F11.Drv.Pass.R4.cut_own T (ConLecheX86.F2.Prove.F11.Drv.Pass.R4.nctx_dup C ctx holes cw _))
    (ConLecheX86.F2.Prove.F11.Drv.Pass.R4.cut_take3 T hin1 hmwIn hrwIn)) hm
  simp only [CutMem] at hm1
  refine key m ?_
  simp only [CutMem]
  xsep hm1

end ConLecheX86.F2.Prove.F11.Drv.Pass
