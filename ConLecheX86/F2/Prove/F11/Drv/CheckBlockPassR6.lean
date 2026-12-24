import ConLecheX86.Prove.F11.Drv.CheckBlockPassR6
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockPass
import ConLecheX86.F2.Prove.F11.Drv.PassNestLive
import ConLecheX86.Prove.F11.Drv.LendSplit
import ConLecheX86.Prove.F11.Drv.MotPosLen
import ConLecheX86.Prove.F11.Drv.SeedsLend
import ConLecheX86.Prove.F11.Drv.NctxLend
import ConLecheX86.Prove.F11.Drv.CbcFold
import ConLecheX86.F2.Prove.F11.RoomLendE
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
import ConLecheX86.F2.Prove.F11.TierLendE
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

theorem roInside_seedsOut (ns : Nat) (a : IArgs T G4.P3.ClassSeeds.Args) (v : List (NestKey × Nat))
    (s' : MachineData) (rt' : BitVec 64) (h1 : a.rt.toNat ≤ rt'.toNat) (h2 : IbRoomOK a.rb rt' a.rl) :
    ROInside a.rt (a.rl.toNat - a.rt.toNat) ((G4.P3.ClassSeeds.sig ns).out a.a v s' a.rt rt') := by
  have hl := h2.le2
  have hlt := rt'.isLt
  simp only [G4.P3.ClassSeeds.sig, G4.P3.ClassSeeds.out]
  refine ROInside.pure_sepConj fun _ => ROInside.sepExists fun dAs => ROInside.pure_sepConj fun hφ => ?_
  obtain ⟨-, hQ, -, hdA⟩ := hφ
  have he : (G4.P3.ClassSeeds.seedsEnd a.rt a.a.ms.length).toNat = a.rt.toNat + 8 + 24 * a.a.ms.length := by
    unfold G4.P3.ClassSeeds.seedsEnd
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  exact (ROInside.of_noRO (SepProp.NoRO.pointsTo64 _ _)).sepConj ((ROInside.of_noRO (seedsMade_noRO _ _ _)).sepConj
    ((ROInside.of_noRO (SepProp.NoRO.memRegion _ _)).sepConj
      (roInside_seedsGaps _ _ _ v dAs rt' (by rw [he]; lia) (by lia) fun p hp => (hdA p hp).2)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 40000 in
theorem r6 {k : Nat} (hk : XInfixAt code k) (FA : FlagsView) (nd ns : Nat) (hns : ns + 112 ≤ nd)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)
    (hcs : (ConLecheX86.F2.Prove.F11.G4.P3.ClassSeeds.seedsC T L ns).Meets 0 (Kraken.Labels.label! "ib_class_seeds"))
    (a : IArgs T PassA) (R : SepProp) (ra : Int64) (t : MachineData) (h7 : Reg7 T L FA nd k a R ra t) :
    Reg6 T L FA nd k a R ra t := by
  intro s g fe1 p1 σ1 σ2 σ3 σ4 r1 hdr0 hdr1 C ctx holes cw rt2 rt3 x rd ms s5 rt4 outs nst O E0
    hrc hbx hbp h12 hax hok hf4 hnp hcls hpos hlive hnf hcv hE0
  obtain ⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩ := id hrc
  obtain ⟨⟨-, -, -, -, hφt, hlim, hneed, -⟩, hrbP⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  obtain ⟨hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ := id hok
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
  have hRdC : RdOK C 88 := hnp.2.2.2.2.2.2.2.2.2.2.2.2
  have hcwl : cw.length = 11 := hnp.1
  subst hbp
  delta CutMem Fr ConLecheX86.F2.Prove.F11.Drv.Pass.KS.cells Keep NctxBody G4.P4.cbcOutE
  simp only [ROCells, sepConj_emp]
  simp only [sepConj_assoc, sepExists_sepConj_left, sepExists_sepConj_right]
  refine wpS_ex6 fun RD => wpS_ex6 fun q1 => wpS_ex6 fun K => wpS_ex6 fun q2 => wpS_ex6 fun Om =>
    wpS_ex6 fun keys => wpS_ex6 fun kw => wpS_ex6 fun tms => ?_
  simp only [sepConj_pure_left_comm]
  refine wpS_pure6 fun ⟨hRD, hOm, hrtRD, hRDq1, hq1K, hKq2, hq2O, hkind, hklv, hkds, hKok, htms, hms, hOmB⟩ => ?_
  simp only [G4.P4.CbA.mj] at *
  simp only [Dread.readOut, sepExists_sepConj_left, sepExists_sepConj_right, sepConj_assoc]
  refine wpS_ex6 fun SA => wpS_ex6 fun Mm => wpS_ex6 fun RC => ?_
  simp only [sepConj_pure_left_comm]
  refine wpS_pure6 fun ⟨hSA, hRC, hmp, hrc32⟩ => ?_
  have h12' : s.regs.r12.toBitVec = RD := h12.trans hRD
  subst h12'
  simp only [Dread.RdCells]
  simp only [b0, List.drop_succ_cons, List.drop_zero]
  have hR9 : RdOK (s.regs.rbp.toBitVec + 72#64) 8 := RdOK.within hRdC (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hR0 : RdOK s.regs.rbp.toBitVec 4 := RdOK.within hRdC (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  obtain ⟨-, -, ⟨-, hrtC, hCrt3, -⟩, hart2, -⟩ := id hf4
  obtain ⟨-, hrt45, hart4, -, -⟩ := id hpos
  have hgl := hroom.le2
  have hRW : WrOK a.rt (a.rl.toNat - a.rt.toNat) := hra.2.2.2
  have hrd4 : RdOK (s.regs.r12.toBitVec + 4#64) 4 := RdOK.within_wr hRW (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hrd24 : RdOK (s.regs.r12.toBitVec + 24#64) 8 := RdOK.within_wr hRW (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  obtain ⟨-, hsw⟩ := harea.guard (slack := 56) (by lia)
  have hsp56 : t.regs.rsp.toBitVec - BitVec.ofNat 64 56 = s.regs.rsp.toBitVec := by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [hsp56] at hsw
  have hW0 : WrOK s.regs.rsp.toBitVec 8 := hsw.within (by simp)
  rw [memRegion_eight s.regs.rsp.toBitVec]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine wpS_ex6 fun w0 => ?_
  xrun hk
  have hmpc := motPosOf_length_classes rd.slots
  have hkl : keys.length = (ClassRead.classes rd.slots).length := by
    simpa only [List.length_map] using congrArg List.length hkind
  xcallIELR2 (roInside_seedsOut T ns) hcs with
    (⟨a.S, a.B, fe1, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
      ⟨s.regs.rbp.toBitVec, cw.take 8, ctx, cw.getD 9 0#64, holes, Om, ms⟩⟩ : IArgs T G4.P3.ClassSeeds.Args)
    (X86WP.Heap.pointsToWords64 Om tms.flatten ∗
      G4.P4.majSegs (G4.P4.CbA.mj x E0 K keys kw Om) ms tms (Om + BitVec.ofNat 64 (64 * keys.length)) rt4)
    (G4.P3.ClassSeeds.msSeedRO Om ms)
    (G4.P3.ClassSeeds.NctxRO s.regs.rbp.toBitVec (cw.take 8) ctx ∗ HsRO (cw.getD 9 0#64) holes) (frame := F6)
  case hl =>
    have hOk : (Om + BitVec.ofNat 64 (64 * keys.length)).toNat = Om.toNat + 64 * keys.length := by
      have := rt4.isLt
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have hRD32 := (s.regs.r12.toBitVec).isLt
    refine lends_msSeed _ Om ms tms _ rt4 (fun i hi => room_rd hRW ?_ ?_) (fun a' n h1 h2 => room_rd hRW ?_ ?_)
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := rt4.isLt; lia
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := rt4.isLt; have := hgl; lia
    · lia
    · lia
  case hx =>
    show _ ⊢ G4.P3.ClassSeeds.cells _
    simp only [G4.P3.ClassSeeds.cells]
    rw [sepConj_comm, sepConj_assoc]
    exact SepProp.entails_refl _
  case hdup => exact nctxX_dup _ _ _ _
  case hmem =>
    refine entails_trans (Q := NctxBody s.regs.rbp.toBitVec ctx holes cw ∗ ?Rst) ?nh1 ?nh2
    case nh1 => simp only [NctxBody]; xent
    case nh2 =>
      refine entails_trans (sepConj_mono_left (nctx_take hnp)) ?_
      simp only [NctxX, NctxRest, G4.P4.CbA.mj]
      delta IAt; dsimp only
      xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs =>
    obtain ⟨-, -, -, -, -, -, -, -, hx34, -, hmsL⟩ := id hcls
    obtain ⟨-, -, -, hx45, -⟩ := id hpos
    obtain ⟨-, -, -, -, -, hholes, hparams, hlvl, -⟩ := id hf4.2.2.1
    refine ⟨rfl, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0))).toNat = holes.length
      have h1 : (lo32 cw 0).toNat = ctx.names.length := hnp.2.1
      rw [hnp.2.2.2.2.2.2.1, ← h1, BitVec.ushiftRight_zero]
      simp only [lo32, BitVec.toNat_setWidth]; lia
    · show (BitVec.setWidth 64 (BitVec.ofNat 32 (Dread.motPosOf rd.slots).length)).toNat = ms.length
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [hms, hkl, ← hmpc]; lia
    · show ms.length < 2 ^ 32
      rw [hms, hkl, ← hmpc]; exact hmp
    · exact Leaf.LiveLs.ext hx45 (Leaf.LiveLs.ext hx34 hlvl)
    · exact fun M hM y hy => ((hmsL M hM).1 y hy).ext hx45
    · intro M hM hn
      obtain ⟨w, hw⟩ := (hmsL M hM).2.1
      refine ⟨⟨w, Store.Ext.node? hx45 hw⟩, ?_⟩
      obtain ⟨n, hn'⟩ := Option.isSome_iff_exists.mp ((hmsL M hM).2.2.1 hn)
      simp only [Store.lsLen?, Option.map_eq_some_iff] at hn'
      obtain ⟨vs, hvs, -⟩ := hn'
      simp only [Store.lsLen?, Store.Ext.viewLs? hx45 hvs, Option.map_some, Option.isSome_some]
    ·
      intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · exact ((hparams q hq).ext hx34).ext hx45
      · exact ((hholes q hq).ext hx34).ext hx45
  case hxargs => trivial
  case hrep => exact hrep
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + (ns + 112) + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra.mono hrt hroom.le2
  case hxacc => trivial
  case harea => exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (pc_end T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · iterate 28 apply any_absorb
      exact hm'
  case hret =>
    intro s1 v σ7 x7 φ7 rt7 hM7 hres7 hrep7 hgeo7 hka7 hext7 hφ7 hext7_pk hrt7 hroom7 hxp
    intro m hm
    delta IAt at hm
    dsimp only at hm
    simp only [G4.P3.ClassSeeds.sig, G4.P3.ClassSeeds.out, sepConj_assoc, sepExists_sepConj_left,
      sepExists_sepConj_right] at hm
    obtain ⟨dAs, hm⟩ := sat_exists hm
    simp only [pure_sepConj_pure_assoc] at hm
    simp only [sepConj_pure_left_comm] at hm
    obtain ⟨⟨hax7, hdl, hQb, hvl, hdAb⟩, hm⟩ := sat_pure_front hm
    have hlive7 := G2.Ctors.ShapeLive.ext hext7 hlive
    have hms32 : ms.length < 2 ^ 32 := by rw [hms, hkl, ← hmpc]; exact hmp
    have hrl7 : rt7.toNat ≤ a.rl.toNat := hroom7.le2
    have hgrt : g.rt.toNat + 8 + 24 * ms.length ≤ rt7.toNat := hQb
    have hdAb' : ∀ p ∈ v.zip dAs, g.rt.toNat ≤ p.2.toNat ∧ p.2.toNat + 4 * p.1.1.ds.length ≤ rt7.toNat := hdAb
    refine h7 _ ⟨σ7, x7, φ7, rt7⟩ fe1 p1 σ1 σ2 σ3 σ4 g.σ r1 hdr0 hdr1 s.regs.rbp.toBitVec ctx holes cw rt2 rt3
      x rd ms s5 rt4 outs nst O g.rt v dAs E0 ?rc ?bx ?bp ?r12 ?ax ?ok hf4 hnp hcls hpos hM7 hext7 hres7 hdl hrt7
      ?rdQ ?rdD ?vlen hlive7 (fun hL e he => ExtKeep.NestLiveC.nfLive_ext hext7 (hnf hL e he)) hcv (hE0.trans hxp) m ?mem
    case rc => exact ⟨htsp, h14, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩
    case bx => exact hbx
    case bp => rfl
    case r12 => exact h12
    case ax => exact hax7
    case ok =>
      exact ⟨hrep7, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo7, hka7, ConLecheX86.Model.Store.Ext.trans hext hext7, Nat.le_trans hφ7 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext7 hext_pk hext7_pk),
        Nat.le_trans hrt hrt7, hroom7⟩
    case rdQ => exact room_rd hRW (by lia) (by lia)
    case rdD =>
      intro p hp
      have h1 := (hdAb' p hp).1
      have h2 := (hdAb' p hp).2
      exact room_rd hRW (by lia) (by lia)
    case vlen => lia
    case mem =>
      have hfc : ConLecheX86.F2.Prove.F11.NestN.Nctx.flatCode outs < 2 ^ 32 := by unfold ConLecheX86.F2.Prove.F11.NestN.Nctx.flatCode; split <;> decide
      have hslot : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec) =
          BitVec.ofNat 64 (ConLecheX86.F2.Prove.F11.NestN.Nctx.flatCode outs) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hax]
        lia
      rw [hslot] at hm
      have hf := cbcOutE_fold x rd ms s5 rt3 rt4 s.regs.r12.toBitVec q1 K q2 Om keys kw tms E0 SA Mm RC
        ⟨hRD, hOm, hrtRD, hRDq1, hq1K, hKq2, hq2O, hkind, hklv, hkds, hKok, htms, hms, hOmB⟩ ⟨hSA, hRC, hmp, hrc32⟩
      refine SepProp.Satisfies.mono ?_ hm
      refine entails_trans (ent_pick2 (R := ?Rr) (nctx_give hnp) hf ?e1) ?e2
      case e1 => simp only [NctxX, NctxRest, sepConj_assoc]; xent
      case e2 =>
        delta CutMem Fr ConLecheX86.F2.Prove.F11.Drv.Pass.KS.cells Keep NctxBody ConLecheX86.Prove.F11.Drv.Pass.NctxBody
        simp only [ROCells, sepConj_emp]
        dsimp only [afterCall]
        xent

end ConLecheX86.F2.Prove.F11.Drv.Pass
