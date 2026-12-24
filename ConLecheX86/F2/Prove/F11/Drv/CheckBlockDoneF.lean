import ConLecheX86.F2.Prove.F11.Drv.CheckBlockDone
import ConLecheX86.F2.Prove.F11.Drv.PassSpecE
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsSpec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockCuts
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockLoops
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockOvl
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersCode
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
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
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Model.Ind ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv.CheckBlock
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.CheckBlock

open ConLecheX86.Prove.F11.Drv.CheckBlockCode (code)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F11.G0 (nameNodupC NArgs StackMem)
open ConLecheX86.Prove.F11.Drv.ReduceMembers (RMA RMOut rmSig)
open ConLecheX86.F2.Prove.F11.Drv.ReduceMembers (rmIC)

section DoneF

variable [XHost] (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
  (hI : I = indCtxK K I.checkConstantVal false)
  (hN : ∀ S B x, SepProp.NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
  (QV : TablesView) (BK : BlockRel) (FA : FlagsView) (PS : PassShapeB) (nd : Nat)

set_option maxRecDepth 8192 in
theorem r_doneF {k : Nat} (hk : XInfixAt code k) (nr np nt nl no : Nat)
    (hle : 64 + nr ≤ nd ∧ 64 + np ≤ nd ∧ nt ≤ nd ∧ 48 + nl ≤ nd ∧ no ≤ nd ∧ 32 ≤ nd)
    (PRf : ConLecheX86.Prove.Env.EnvImg → Store → PassViewB) (PL : PassLive)
    (hPL : ∀ st st' q, Store.Ext st st' → PL st q → PL st' q)
    (hPRreg : ∀ (Ex : ConLecheX86.Prove.Env.EnvImg) (st : Store) (R : RO) (b : Blk) (blk : List CInfoH)
      (pp : BitVec 64) (q : BlockPass) (r1 r2 : BitVec 64), PRf Ex st R b blk pp q r1 r2 ⊢ RoomBytes r1 (r2.toNat - r1.toNat) ∗
        anyHeap)
    (hPS : PSTransfer PS)
    (hpins : BoolPinsLaw (tierE W K I hI hN))
    (hrm : (rmIC (tierE W K I hI hN) nr).Meets 0 (Kraken.Labels.label! "ib_reduce_members"))
    (hir : (ConLecheX86.F2.Prove.F11.G2.isRecC (tierE W K I hI hN)).Meets 0 (Kraken.Labels.label! "ib_is_rec"))
    (hps : (passICE (tierE W K I hI hN) (envLinkE W) PRf PL PS np).Meets 0 (Kraken.Labels.label! "ib_check_block_pass"))
    (htb : (tablesKW (tierE W K I hI hN) QV FA nt).Meets 0 (Kraken.Labels.label! "ib_block_tables"))
    (htl : (tailEC W K I hI hN PRf PL QV BK nl).Meets 0 (Kraken.Labels.label! "ib_check_block_tail"))
    (hpop : (ConLecheX86.F2.Prove.F11.G2.ovlPopToICN (tierE W K I hI hN) no).Meets 0 (Kraken.Labels.label! "ovl_pop_to"))
    (a : IArgs (tierE W K I hI hN) CbA) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : GM (tierE W K I hI hN)) :
    (cuts W K I hI hN QV BK FA PS nd a R ra t).Region
      ((cbIC W K I hI hN QV BK FA PS nd).Outcome 0 a R ra t) (.done g) := by
  obtain ⟨hnr, hnp, hnt, hnl, hno, hn32⟩ := hle
  xenter hk
  obtain ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hcoh⟩, hgm, hnds, hnp0⟩ := hpre
  obtain ⟨hrep, hgeo, hka, hφg, hφg_pk, hrt1, hrt2, hroom⟩ := id hgm
  obtain ⟨⟨-, -, hregs, -, hφ, hlim, hneed, hroom0⟩, hwargs⟩ := id hargs
  obtain ⟨-, hIh, hSH, hIm, hml, hlive, hdecl, hnode, hbk, hfa, hflags, hps0, hlen, htop, hnowrap⟩ := id hregs
  obtain ⟨hka0, hra, ⟨hRacc, hbacc⟩, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (64 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hS' : s.regs.r14.toBitVec = a.S := by rw [h14]; exact hS
  have hB' : s.regs.r15.toBitVec = a.B := by rw [h15]; exact hB
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have h1 := harea.below (n := 64) (by lia)
    have e : t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := s.regs.rsp.toBitVec.isLt
      lia
    rwa [e] at h1
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hra2 : IbRoomAcc a.S g.rt2 a.rl := hra.mono (by lia) hroom.le2
  have hsp56 : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; try ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (by lia)
  rw [hsp56] at hsr hsw
  have e8 : (s.regs.rsp.toBitVec + 8#64) - s.regs.rsp.toBitVec = 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e16 : (s.regs.rsp.toBitVec + 16#64) - s.regs.rsp.toBitVec = 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsw8 : WrOK (s.regs.rsp.toBitVec + 8#64) 8 := hsw.within (by rw [e8]; decide)
  have hsw16 : WrOK (s.regs.rsp.toBitVec + 16#64) 8 := hsw.within (by rw [e16]; decide)
  have hsr8 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := RdOK.of_wr hsw8
  have hsr16 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := RdOK.of_wr hsw16
  xrun hk
  xcallI hrm with (⟨a.S, a.B, a.fe, g.x, a.σ, g.φ, a.lo, a.lim, a.rb, g.rt2, a.rl,
    ⟨a.a.mode, a.a.R, a.a.b, a.a.pa, a.a.p, a.a.hdr, a.a.mw⟩⟩ : IArgs (tierE W K I hI hN) RMA) (frame := F1)
  case hmem =>
    simp only [IAt, rmSig]
    xent
  case h14 => exact hS'
  case h15 => exact hB'
  case hregs => exact ⟨by rw [← hrbx]; rfl, hIh, hSH, hIm, hml, hlive, htop⟩
  case hrep => exact hrep
  case htop => exact Nat.le_trans hφg hφ
  case hlo => exact hlim
  case hneed => show a.lo.toNat + (64 + nr) + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra2
  case hxacc => exact ⟨hRacc, hbacc⟩
  case harea => exact harea'
  case hal => exact hal'
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (cb_end_of W K I hI hN QV BK FA PS nd hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · cbdrop hm'
  case hret =>
    intro s1 ms σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrr1 hroom1
    dsimp only at hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrr1 hroom1
    have hrel : RMRel a.a.p.members ms := reduceMembers_shape hM1
    delta IAt
    dsimp only [rmSig]
    simp only [RMOut, sepExists_sepConj_left, sepExists_sepConj_right]
    refine wpS_sat_ex fun hdr' => ?_
    refine wpS_sat_ex fun mw' => ?_
    simp only [sepConj_assoc, sepConj_pure_left_comm]
    refine wpS_pure_l fun hfacts => ?_
    obtain ⟨hrax1, hspan1, hl9, h6, hjo, hml2, hmjo, hmi⟩ := hfacts
    have hSH1 : G2.ShapeHdr ((g.rt2, hdr') :: (g.rt2 + 72#64, mw') :: a.a.R) a.a.b
        { a.a.p with members := ms } hdr' :=
      shape_transfer hSH hIm hml hcoh hrel hl9 h6 hjo hml2 hmjo hmi
    have hlive1 : G2.ShapeLive σ1.store { a.a.p with members := ms } :=
      shapeLive_transfer (ShapeLive.ext hext1 hlive) hrel hres1
    have hdecl1 : DeclAgree { a.a.p with members := ms } := declAgree_transfer hdecl hrel
    have hnode1 : ∀ ms' ∈ ({ a.a.p with members := ms } : BlockShape).members,
        ∃ w, σ1.store.node? ms'.cvT.name = some (.n w) := names_transfer hnode hext1 hrel
    have hflags1 : ShFlags { a.a.p with members := ms } hdr' := shFlags_transfer hflags hjo
    have hlive0 : G2.ShapeLive σ1.store a.a.p := ShapeLive.ext hext1 hlive
    xrun hk
    xcallI hir with (⟨a.S, a.B, a.fe, x1, σ1, φ1, a.lo, a.lim, a.rb, rt1, a.rl,
      ⟨a.a.mode, a.a.R, a.a.b, a.a.pa, a.a.p⟩⟩ : IArgs (tierE W K I hI hN) G2.ShA) (frame := F2)
    case hmem =>
      simp only [IAt, G2.isRecSig]
      xent
    case h14 => exact hS'
    case h15 => exact hB'
    case hregs => exact ⟨by rw [← hrbx]; rfl, ⟨a.a.hdr, hIh, hSH⟩, hlive0⟩
    case hrep => exact hrep1
    case htop => exact Nat.le_trans hφ1 (Nat.le_trans hφg hφ)
    case hlo => exact hlim
    case hneed => show a.lo.toNat + 32 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hroom => exact hroom1
    case hacc => exact hka1
    case hracc => exact hra.mono (Nat.le_trans (by lia) hrr1) hroom1.le2
    case hxacc => exact hRacc
    case harea => exact harea'
    case hal => exact hal'
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (cb_end_of W K I hI hN QV BK FA PS nd hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · cbdrop hm'
    case hret =>
      intro s2 isRec σ2 x2 φ2 rt2 hM2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrr2 hroom2
      dsimp only at hM2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrr2 hroom2
      delta IAt
      dsimp only [G2.isRecSig]
      simp only [sepConj_assoc, sepConj_pure_left_comm]
      refine wpS_pure_l fun hrt21 => ?_
      refine wpS_sat (P' :=
        ConLecheX86.F2.Prove.F7.KCells (tierE W K I hI hN).V a.S a.B x2 ∗ KnotWords a.S a.lim φ2 false ∗ IbRoom a.S a.rb rt2 a.rl ∗
          (ROCells ((g.rt2, hdr') :: (g.rt2 + 72#64, mw') :: a.a.R) ∗ a.a.b.cells) ∗
          memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗
          (memRegion (g.rt2 + BitVec.ofNat 64 (72 + 40 * a.a.p.k))
              (rt1.toNat - (g.rt2.toNat + 72 + 40 * a.a.p.k)) ∗
            Frame ra t s.regs.rsp.toBitVec (n0 W K I hI hN a) ∗
            memRegion a.rt (g.rt2.toNat - a.rt.toNat) ∗ R)) (fun m hm => ?hfrz) ?hcall
      case hfrz =>
        have h1 : m ⊨ (g.rt2 ↦₆₄* hdr') ∗ ((g.rt2 + 72#64) ↦₆₄* mw') ∗ ROCells a.a.R ∗
            (ConLecheX86.F2.Prove.F7.KCells (tierE W K I hI hN).V a.S a.B x2 ∗ KnotWords a.S a.lim φ2 false ∗
              IbRoom a.S a.rb rt2 a.rl ∗ a.a.b.cells ∗
              memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗
              memRegion (g.rt2 + BitVec.ofNat 64 (72 + 40 * a.a.p.k))
                (rt1.toNat - (g.rt2.toNat + 72 + 40 * a.a.p.k)) ∗
              Frame ra t s.regs.rsp.toBitVec (n0 W K I hI hN a) ∗
              memRegion a.rt (g.rt2.toNat - a.rt.toNat) ∗ R) := Satisfies.mono (by xent) hm
        exact Satisfies.mono (by xent) (frz_shape_cells h1)
      case hcall =>
        have hext12 : a.σ.store.Ext σ2.store := hext1.trans hext2
        have hext12_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)
        have hlive2 : G2.ShapeLive σ2.store { a.a.p with members := ms } := ShapeLive.ext hext2 hlive1
        have hnode2 : ∀ ms' ∈ ({ a.a.p with members := ms } : BlockShape).members,
            ∃ w, σ2.store.node? ms'.cvT.name = some (.n w) := names_transfer hnode hext12 hrel
        have hPSnew : PS σ2.store ((g.rt2, hdr') :: (g.rt2 + 72#64, mw') :: a.a.R) a.a.b a.a.block g.rt2
            { a.a.p with members := ms } := by
          have h := hPS a.σ.store σ2.store a.a.R [] a.a.b a.a.block a.a.pa g.rt2 a.a.p a.a.hdr a.a.mw
            hdr' mw' ms
            hps0 hIh hIm hSH.1 hml hcoh hext12 hl9 h6 hjo hml2 hmjo hmi
            (rmrel_length hrel) (fun i hi => rmrel_getElem? hrel i hi)
            (fun ms' hms' => LiveE.ext hext2 (hres1 ms' hms'))
          simpa using h
        have hIn1 : InRO ((g.rt2, hdr') :: (g.rt2 + 72#64, mw') :: a.a.R) g.rt2 hdr' := InRO.head _ _ _
        have hShAt : G2.ShapeAt ((g.rt2, hdr') :: (g.rt2 + 72#64, mw') :: a.a.R) a.a.b g.rt2
            { a.a.p with members := ms } (ShFlags { a.a.p with members := ms }) :=
          ⟨hdr', hIn1, hSH1, hflags1⟩
        xrun hk
        simp only [passICE, ibXCPS, envLinkE, id] at hps
        refine wpS_callIXW (tierE W K I hI hN) (F := ?F3) (by xtgt) hps
          (⟨a.S, a.B, a.fe, x2, σ2, φ2, a.lo, a.lim, a.rb, rt2, a.rl,
            ⟨⟨a.a.mode, (g.rt2, hdr') :: (g.rt2 + 72#64, mw') :: a.a.R, a.a.b, g.rt2,
              { a.a.p with members := ms }⟩, isRec, a.a.block⟩⟩ : IArgs (tierE W K I hI hN) PassA)
          ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal ?hdf
          ?hret ?hend
        case hmem =>
          simp only [IAt]
          xent
        case h14 => exact hS'
        case h15 => exact hB'
        case hregs =>
          refine ⟨⟨⟨?_, ⟨hdr', hIn1, hSH1⟩, hlive2⟩, ?_, hdecl1, hnode2, hShAt, htop, hnowrap⟩, hPSnew⟩
          · show _ = g.rt2
            rw [← hrax1]; rfl
          · have hr : s2.regs.rax.toBitVec.toNat = isRec.toNat := hres2
            have h2 : isRec.toNat ≤ 1 := by cases isRec <;> simp
            have e : ((BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).setWidth 32).toNat
                = isRec.toNat := by
              simp only [BitVec.toNat_setWidth]
              lia
            exact e
        case hw => exact ⟨ConLecheX86.F2.Prove.F11.RbPos.of_rb hwargs.1 rfl, ConLecheX86.F2.Prove.F11.RbSize.of_rbl hwargs.2.1 rfl rfl,
          ConLecheX86.F2.Prove.F11.NoneOpen.of_ext hwargs.2.2 hext12⟩
        case hrep => exact hrep2
        case htop => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 (Nat.le_trans hφg hφ))
        case hlo => exact hlim
        case hneed => show a.lo.toNat + (64 + np) + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
        case hroom => exact hroom2
        case hacc => exact hka2
        case hracc => exact hra.mono (Nat.le_trans (Nat.le_trans (by lia) hrr1) hrr2) hroom2.le2
        case hxacc =>
          refine ⟨frz_roacc ?_ ?_ hRacc, hbacc⟩
          · refine RdOK.within_wr hra.2.2.2 ?_
            have b1 := g.rt2.isLt; have b2 := a.rt.isLt; have b3 := a.rl.isLt
            have b4 := hroom1.le2
            rw [hl9, BitVec.toNat_sub]
            lia
          · refine RdOK.within_wr hra.2.2.2 ?_
            have b1 := g.rt2.isLt; have b2 := a.rt.isLt; have b3 := a.rl.isLt
            have b4 := hroom1.le2
            rw [hml2, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
            lia
        case harea => exact harea'
        case hal => exact hal'
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl (cb_end_of W K I hI hN QV BK FA PS nd hg' ?_ ?_ hkept ?_))
          · rw [F7.callEntry_r14]; exact h14
          · rw [F7.callEntry_r15]; exact h15
          · cbdrop hm'
        case hret =>
          intro s3 q σ3 x3 φ3 rt3 hM3 hres3 hrep3 hgeo3 hka3 hext3 hφ3 hext3_pk hrr3 hroom3
          dsimp only at hM3 hres3 hrep3 hgeo3 hka3 hext3 hφ3 hext3_pk hrr3 hroom3
          delta IAt
          dsimp only
          have hext13 : a.σ.store.Ext σ3.store := hext1.trans (hext2.trans hext3)
          have hext13_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 (hext2.trans hext3) hext1_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 hext3 hext2_pk hext3_pk))
          have hlive3 : G2.ShapeLive σ3.store a.a.p := ShapeLive.ext hext13 hlive
          simp only [Frame]
          xrun hk
          simp only [tablesKW] at htb
          refine wpS_callKW (tierE W K I hI hN) (F := ?F4) (by xtgt) htb
            (⟨a.S, a.B, q.env1, x3, σ3, φ3, a.lo, a.lim, a.rb, rt3, a.rl,
              ⟨a.a.mode, a.a.R, a.a.b, a.a.pa, a.a.p⟩⟩ : IArgs (tierE W K I hI hN) TabA)
            ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal ?hdf
            ?hret ?hend
          case hw => trivial
          case hmem =>
            simp only [IAt, sepConj_emp]
            rw [show ROCells ((g.rt2, hdr') :: (g.rt2 + 72#64, mw') :: a.a.R)
                = (g.rt2 ↦₆₄ᵣ* hdr') ∗ ((g.rt2 + 72#64) ↦₆₄ᵣ* mw') ∗ ROCells a.a.R from rfl]
            xent
          case h14 => exact hS'
          case h15 => exact hB'
          case hregs => exact ⟨⟨by rw [← hrbx]; rfl, ⟨a.a.hdr, hIh, hSH⟩, hlive3⟩, hfa, hdecl⟩
          case hrep => exact hrep3
          case htop => exact Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1
            (Nat.le_trans hφg hφ)))
          case hlo => exact hlim
          case hneed => show a.lo.toNat + nt + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
          case hroom => exact hroom3
          case hacc => exact hka3
          case hracc =>
            exact hra.mono (Nat.le_trans (Nat.le_trans (Nat.le_trans (by lia) hrr1) hrr2) hrr3)
              hroom3.le2
          case hxacc => exact ⟨hRacc, hbacc⟩
          case harea => exact harea'
          case hal => exact hal'
          case hdf => first | rfl | exact hdf
          case hend =>
            intro ra' a' s' hg' hm'
            refine Runs.done (Or.inl (cb_end_of W K I hI hN QV BK FA PS nd hg' ?_ ?_ hkept ?_))
            · rw [F7.callEntry_r14]; exact h14
            · rw [F7.callEntry_r15]; exact h15
            · cbdrop hm'
          case hret =>
            intro s4 v σ4 x4 φ4 rt4 hM4 hres4 hrep4 hgeo4 hka4 hext4 hφ4 hext4_pk hrr4 hroom4 hkeep4
            dsimp only at hM4 hres4 hrep4 hgeo4 hka4 hext4 hφ4 hext4_pk hrr4 hroom4 hkeep4
            delta IAt
            dsimp only
            xrun hk
            case ht =>
              xend
              refine cb_end W K I hI hN QV BK FA PS nd GiveUp.exhausted h14 h15
                (by first | rfl | exact hdf) hkept ?_
              cbdrop hm
            have hz : (s4.regs.rax.toBitVec == 0#64) = false := by assumption
            rcases v with _ | Q
            ·
              exfalso
              have h0 : s4.regs.rax.toBitVec = 0#64 := hres4.1 rfl
              simp [h0] at hz
            ·
              dsimp only
              simp only [sepExists_sepConj_left, sepExists_sepConj_right]
              refine wpS_sat_ex fun q1 => ?_
              refine wpS_sat_ex fun q2 => ?_
              simp only [sepConj_assoc, sepConj_pure_left_comm]
              refine wpS_pure_l fun hq => ?_
              obtain ⟨hq3, hq12, hq4⟩ := hq
              xrun hk
              have hlive4 : G2.ShapeLive σ4.store a.a.p := ShapeLive.ext hext4 hlive3
              have hliveq4 : G2.ShapeLive σ4.store q.p := ShapeLive.ext hext4 hres3.1
              have hpl4 : PL σ4.store q := hPL σ3.store σ4.store q hext4 hres3.2
              have hroacc4 : ROAcc ([(g.rt2, hdr'), (g.rt2 + 72#64, mw')] ++ a.a.R) :=
                frz_roacc (RdOK.within_wr hra.2.2.2 (by
                    have b1 := g.rt2.isLt; have b2 := a.rt.isLt; have b3 := a.rl.isLt
                    have b4 := hroom1.le2
                    rw [hl9, BitVec.toNat_sub]; lia))
                  (RdOK.within_wr hra.2.2.2 (by
                    have b1 := g.rt2.isLt; have b2 := a.rt.isLt; have b3 := a.rl.isLt
                    have b4 := hroom1.le2
                    rw [hml2, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia))
                  hRacc
              refine r_done_tailF W K I hI hN QV BK FA PS nd hk nl no hnl hno PRf PL htl hpop a R
                (memRegion a.rt (g.rt2.toNat - a.rt.toNat) ∗
                  memRegion (g.rt2 + BitVec.ofNat 64 (72 + 40 * a.a.p.k))
                    (rt1.toNat - (g.rt2.toNat + 72 + 40 * a.a.p.k)) ∗
                  memRegion rt3 (q1.toNat - rt3.toNat))
                (memRegion q2 (rt4.toNat - q2.toNat)) ra t _ s.regs.rsp.toBitVec (n0 W K I hI hN a)
                s3.regs.rax.toBitVec s4.regs.rax.toBitVec q1 q2 rt2 rt3 rt4
                [(g.rt2, hdr'), (g.rt2 + 72#64, mw')] q Q x4 φ4 σ4 σ3.store hext4 ?hok ?hpacc ?hS1 ?hS2 ?hrsp ?hrdi ?hrsi ?h14' ?h15'
                hS hB ?hdf' ?hkept' ?hrun _ _ ?hE _ ?hP
              case hrsp => rfl
              case hpacc =>
                refine RdOK.within_wr hra.2.2.2 ?_
                have b1 := rt2.isLt; have b2 := a.rt.isLt; have b3 := a.rl.isLt
                have b4 := hroom4.le2
                rw [BitVec.toNat_sub]
                lia
              case hrdi => rfl
              case hrsi => rfl
              case hE =>
                intro st pc hout
                exact Runs.done (Or.inl hout)
              case h14' => first | rfl | exact h14
              case h15' => first | rfl | exact h15
              case hdf' => first | rfl | exact hdf
              case hkept' => first | exact hkept | rfl
              case hok =>
                refine ⟨by lia, hal', ?_, ?_, harea', hlim, by lia, hφ, hrep4, hka4,
                  ConLecheX86.F2.Prove.F11.IGeom.trans _ hgeo (ConLecheX86.F2.Prove.F11.IGeom.trans _ hgeo1 (ConLecheX86.F2.Prove.F11.IGeom.trans _ hgeo2
                    (ConLecheX86.F2.Prove.F11.IGeom.trans _ hgeo3 hgeo4))), hext13.trans hext4,
                  Nat.le_trans hφ4 (Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφg))), (ConLecheX86.F2.Prove.F7.KPadsKept.trans (Store.Ext.refl _) (hext13.trans hext4) hφg_pk
                    (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext13 hext4 hext13_pk hext4_pk)),
                  hroom4, ?_, ?_, by lia, hq12, hq4, hroacc4, hbacc, hbk, hliveq4, hpl4, hlive4,
                  hres4.2 Q rfl, htop, hnowrap, ?_⟩
                · simpa using hsr
                · simpa using hsw
                · exact hra.mono (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans
                    (by lia) hrr1) hrr2) hrr3) hrr4) hroom4.le2
                · exact Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans
                    (by lia) hrr1) hrr2) hrr3) hrr4
                · exact tabLive_of_tablesRes I hM4 hres4 rfl hlive3 hext4 hrep4.1.wf (Store.Ext.refl _)
              case hrun =>
                intro fe5 σ5 x5 hl hrep5 hext5
                have hOKgm : (tierE W K I hI hN).V.hOK a.fe a.σ.store a.x.hs := by
                  have h := hgm.1.2.2.2.1
                  rwa [hgm.2.1.2.2.1] at h
                refine ⟨?_, ?_, ?_⟩
                · exact ⟨_, rfl, checkBlockQ_run_pins W K I hI hN hpins hOKgm hnp0 (Store.Ext.refl _)
                    hrep.1.wf hnds.1 hnds.2 hM1 hM2 hM3 hM4 hl rfl⟩
                · exact fe5_popOvlTo W K I hI hN a hrep hM3 hl
                · exact tail_lookupOK_popped' hrep hrep5 ((hext13.trans hext4).trans hext5)
                    (fe5_grows W K I hI hN a hM3 hl) (fe5_popOvlTo W K I hI hN a hrep hM3 hl)
              case hS1 =>
                have hb := rt1.isLt
                have e72 : (g.rt2 + 72#64).toNat = g.rt2.toNat + 72 := by
                  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
                have ec : (g.rt2 + BitVec.ofNat 64 (72 + 40 * a.a.p.k)).toNat
                    = g.rt2.toNat + (72 + 40 * a.a.p.k) := by
                  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
                have hrt21' : rt2.toNat = rt1.toNat := by rw [hrt21]
                refine junk_out (hPRreg _ _ _ _ _ _ _ _ _) ?_
                refine room_tile_lo6_hS1_rb (c := g.rt2 + BitVec.ofNat 64 (72 + 40 * a.a.p.k)) (d := rt2)
                  (e := rt3) (Entails.refl _) (by rw [hl9]; lia) (by rw [hl9]; lia)
                  (by rw [hml2]; lia) (by rw [hml2]; have := rt1.isLt; lia)
                  (Entails.of_eq (by simp only [ec, hrt21, Nat.add_assoc]))
                  (Entails.refl _) (Entails.refl _) (by lia) (by lia) (by lia)
                  (by lia) (by lia) (by lia)
              case hS2 => exact memRegion_span q2 rt4
              case hP =>
                rw [hkeep4]
                delta TailCells
                refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
                  (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
                  (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
                  (sepConj_mono_left (pointsTo64_memRegion _ _)))))))))))) ?_
                rw [show ([(g.rt2, hdr'), (g.rt2 + 72#64, mw')] ++ a.a.R)
                    = (g.rt2, hdr') :: (g.rt2 + 72#64, mw') :: a.a.R from rfl,
                  show ROCells ((g.rt2, hdr') :: (g.rt2 + 72#64, mw') :: a.a.R)
                    = (g.rt2 ↦₆₄ᵣ* hdr') ∗ ((g.rt2 + 72#64) ↦₆₄ᵣ* mw') ∗ ROCells a.a.R from rfl]
                xent

end DoneF

end ConLecheX86.F2.Prove.F11.Drv.CheckBlock
