import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailCuts
import ConLecheX86.F2.Prove.F11.Drv.ConsRecsBare
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G2.IsRecK
import ConLecheX86.F2.Prove.F7.KFacts
import X86WP.Loop.Tactic
import ConLecheX86.F2.Compose.Bridge.Ovl
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsSpec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.ConsRecsBareCode
import ConLecheX86.F2.Prove.F11.Drv.PushersSpec
import ConLecheX86.F2.Prove.F11.Drv.TailModel
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.IsRecCuts
import ConLecheX86.F2.Prove.F11.G2.IsRecR0
import ConLecheX86.F2.Prove.F11.G2.IsRecR1
import ConLecheX86.F2.Prove.F11.G2.IsRecR2
import ConLecheX86.F2.Prove.F11.G2.IsRecR3
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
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
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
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

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.CheckBlockTail

open_if_ns ConLecheX86.F2.Prove.F11.Drv
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.F2.Prove.F11.Drv.ConsRecsBare (ro_eq roAcc_rd split8 frame5)

theorem and4_eq_zero (X : BitVec 32) : (X &&& 4#32 = 0#32) ↔ X.getLsbD 2 = false := by
  constructor
  · intro h
    have := congrArg (fun y => y.getLsbD 2) h
    simpa [BitVec.getLsbD_and] using this
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hi2 : i = 2
    · subst hi2; rw [h]; rfl
    · have : (4#32).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat, show (4:Nat) = 2^2 from rfl, Nat.testBit_two_pow]
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; lia
      rw [this, Bool.and_false]

theorem sat_pure_front {φ : Prop} {X : SepProp} {m : Mem 64} (h : m ⊨ ⌜φ⌝ ∗ X) : φ ∧ m ⊨ X := by
  obtain ⟨h, hh, hm⟩ := h
  rw [pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hm⟩

/-- The access facts of two chunk lists append. -/
theorem roAcc_append [XHost] : ∀ (A B : RO), ROAcc A → ROAcc B → ROAcc (A ++ B)
  | [], _, _, hB => hB
  | _ :: A, B, hA, hB => ⟨hA.1, roAcc_append A B hA.2 hB⟩

local syntax "xdropB " term : tactic
macro_rules
  | `(tactic| xdropB $h) => `(tactic|
      (have h0 := ConLecheX86.Prove.F7.any_frame $h
       repeat (first
         | with_reducible exact h0
         | replace h0 := ConLecheX86.Prove.F7.any_absorb h0)))

section Proof

variable [XHost] (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
  (hI : I = indCtxK K I.checkConstantVal false)
  (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
/-- **The region of the entry cut.** -/
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailCode.code k)
    (BK : BlockRel) (nd : Nat) (FR : Store → RO → BitVec 64 → TargetMajor → Nat → Prop)
    (hnd : 32 ≤ nd ∧ 96 ≤ nd)
    (h_isRec : (ConLecheX86.F2.Prove.F11.G2.isRecKC (tierE W K I hI hN)).Meets 0 (Kraken.Labels.label! "ib_is_rec"))
    (h_flags : (@ConLecheX86.F2.Prove.F11.Drv.BlockFlagsCheck.bfC RState I _).Meets 0 (Kraken.Labels.label! "ib_block_flags_check"))
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (tierE W K I hI hN).V) (PR : ConLecheX86.Prove.Env.EnvImg → Store → PassViewB)
    (w : PW) (a : IArgs (tierE W K I hI hN) TailA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts (tierE W K I hI hN) L PR TailPL TabsQV BK nd FR w a R ra t).Region
      ((tailXC (tierE W K I hI hN) L PR TailPL TabsQV BK nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hwf, hgen⟩ := hpre
  obtain ⟨⟨h14, h15, hregs, hrep, hphi, hslack, hneed, hroom⟩, hxEx, -⟩ := id hargs
  obtain ⟨hdi, hsi, hR1, hBK, hLive, hPLq, hLive0, hQb, hbtop, hbnw⟩ := id hregs
  obtain ⟨hka, hracc, ⟨hRacc, hbacc, -⟩, harea⟩ := id hacc
  obtain ⟨hppRd, hppSpan, hRnAcc, hRn32, hShRd, hRdMs, hPassGen, hkflat, -⟩ := id hwf
  obtain ⟨hdr, mw, cw, hshin, hG2hdr, hrsT, hnoRules, hrecsE⟩ := hShRd
  obtain ⟨hbx, hbp, h12, h13, h14s, h15s⟩ := hsaved
  have hhl : hdr.length = 9 := hG2hdr.1
  have hhdrIn : InRO (w.Rn ++ a.a.R) w.p1 hdr := hshin.hdrIn
  have hneed' : a.lo.toNat + (48 + nd) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h40 : a.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hrl := s.regs.rsp.toBitVec.isLt
  have hr40 : (s.regs.rsp.toBitVec - 40#64).toNat = s.regs.rsp.toBitVec.toNat - 40 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have harea40 : StackArea a.lo (s.regs.rsp.toBitVec - 40#64) := by
    have h := harea.below (n := 40) (by lia)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec - 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
  have hr48 : (s.regs.rsp.toBitVec - 40#64 - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 48 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have harea48 : StackArea a.lo (s.regs.rsp.toBitVec - 40#64 - 8#64) := by
    have h := harea.below (n := 48) (by lia)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 48) (by lia)
  have hRacc' : ROAcc (w.Rn ++ a.a.R) := roAcc_append _ _ hRnAcc hRacc
  have hrdHdr : RdOK w.p1 (8 * hdr.length) := roAcc_rd hRacc' hhdrIn
  rw [hhl] at hrdHdr
  rw [← hsp]
  simp only [PW.rest, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
  rw [frame5 h40, ← ro_eq hhdrIn, ConLecheX86.WordArrays.wordsRO_split w.p1 hdr 3 (by lia), ← hdi]
  rw [← hdi] at hppRd
  xrun hk
  case ht =>
    rename_i hz
    have hbit : (lo32 hdr 3).getLsbD 2 = false := (and4_eq_zero _).mp hz
    have hsomeF : a.a.q.p.flags.isSome = false := by rw [← hshin.flags]; exact hbit
    have hfl0 : a.a.q.p.flags = none := by
      cases hq : a.a.q.p.flags with
      | none => rfl
      | some f => rw [hq] at hsomeF; exact absurd hsomeF (by simp)
    have hdoneN : DoneN (tierE W K I hI hN) a a.σ := by
      show (@checkBlockFlags RState (tierE W K I hI hN).I (qv (tierE W K I hI hN) a) : RM Unit) a.σ
        = .ok ((), a.σ)
      rw [TailModel.checkBlockFlags_none (qv (tierE W K I hI hN) a) hfl0]
      rfl
    xcut (Cut.nofl (⟨a.σ, a.x, a.φ, a.rt⟩ : GN (tierE W K I hI hN)))
    case pre =>
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨s, hsp, hargs, hacc⟩, ?_, hwf, hgen, hrep,
        ?_, hka, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, hroom⟩, hdoneN, Nest.EnvPfxKeep.of_eq hxEx⟩
      · dsimp only; rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · exact hdi
      · rfl
      · exact hsi
      · exact h14s
      · exact h15s
      · first | rfl | exact hdf | assumption
      · first | exact hkept | assumption | exact ⟨rfl, rfl, rfl, rfl⟩
      · rw [← h14s]; exact h14
      · rw [← h15s]; exact h15
      · rw [← hsp]; exact hal
      · exact ⟨ConLecheX86.F2.Prove.F7.Geom.refl _, (tierE W K I hI hN).V.tGeom_refl _, rfl,
          (tierE W K I hI hN).V.keptGeom_refl _, (tierE W K I hI hN).V.envG_refl _⟩
    case mem =>
      simp only [FrameM, PW.rest, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp,
        Nat.sub_self, memRegion_zero]
      rw [← ro_eq hhdrIn, ConLecheX86.WordArrays.wordsRO_split w.p1 hdr 3 (by lia)]
      rw [hdi, hbx, hbp, h12, h13] at hm
      xnormt
      xsep hm
  rename_i hnz
  have hbit : (lo32 hdr 3).getLsbD 2 = true := by
    cases hb : (lo32 hdr 3).getLsbD 2
    · exact absurd ((and4_eq_zero _).mpr hb) (by intro h0; rw [h0] at hnz; exact absurd hnz (by decide))
    · rfl
  have hsomeF : a.a.q.p.flags.isSome = true := by rw [← hshin.flags]; exact hbit
  obtain ⟨fl, hfl⟩ : ∃ fl, a.a.q.p.flags = some fl := Option.isSome_iff_exists.mp hsomeF
  obtain ⟨lv, hlv⟩ := hPLq.2.1
  refine F2.Prove.F11.wpS_callIE _ (F := ?F1) (by xtgt) h_isRec
    (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.lo, a.lim, a.rb, a.rt, a.rl,
    ⟨a.a.mode, w.Rn ++ a.a.R, a.a.b, w.p1, a.a.q.p⟩⟩ : IArgs (tierE W K I hI hN) G2.ShA) ?hmem ?h14 ?h15 ?hregs
    ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hxargs => trivial
  case hmem => simp only [IAt, G2.isRecSig]; xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨rfl, ⟨hdr, hhdrIn, hG2hdr⟩, hLive⟩
  case hrep => exact hrep
  case htop => exact hphi
  case hlo => exact hslack
  case hneed => show a.lo.toNat + 32 + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat; lia
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hracc
  case hxacc => exact hRacc'
  case harea => exact harea48
  case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; lia
  case hdf => first | rfl | exact hdf | assumption
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of (tierE W K I hI hN) hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; first | exact h14s | assumption | rfl
    · rw [F7.callEntry_r15]; first | exact h15s | assumption | rfl
    · xdropB hm'
  case hret =>
    intro s1 isRec sg1 x1 phi1 rt1 hmod1 hres1 hrep1 hgeo1 hacc1 hext1 hphi1 hext1_pk hrt1 hroom1 hx1
    have hb01 : isRec.toNat ≤ 1 := by cases isRec <;> simp
    simp only [IAt]
    xrun hk
    xcallHe h_flags with (⟨sg1, a.S, a.B, sg1.store, x1.img, x1.env, a.fe, a.lo, a.lim, lv,
      w.Rn ++ a.a.R, a.a.q.p, w.p1, hdr, mw, cw, isRec, w.rd, a.a.q.cls⟩ :
      @ConLecheX86.F2.Prove.F11.Drv.BlockFlagsCheck.BFArgs RState I) (frame := F2)
    case hd => decide
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F11.Drv.BlockFlagsCheck.bfC, ConLecheX86.F2.Prove.F11.Drv.BlockFlagsCheck.Cells, tierE, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.F2.Prove.F7.KView.withEnv,
        KnotWords, LimitCell, FuelCell, TowerCell, memRegion_zero, G2.isRecSig]
      rw [split8 (lo := a.lo) (r := s.regs.rsp.toBitVec - 40#64)
            (q := s.regs.rsp.toBitVec - 40#64 - 8#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia)]
      xnormt
      xent
    case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; lia
    case hdf => first | rfl | exact hdf | assumption
    case hargs =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, hrep1.1, hrep1.2.2.1.1, hshin, hRdMs, ?_, ?_, ?_⟩, ?_⟩
      · rw [F7.callEntry_r14]; first | exact h14 | (rw [← h14s]; exact h14) | assumption
      · rw [F7.callEntry_r15]; first | exact h15 | (rw [← h15s]; exact h15) | assumption
      · rfl
      · have hr : s1.regs.rax.toBitVec.toNat = isRec.toNat := hres1
        simp only [callEntry, Reg64s.get64, Reg64s.set64]
        simp only [BitVec.toNat_setWidth]
        lia
      · rfl
      · first | exact (tierE W K I hI hN).store_eq sg1 | rfl
      · intro M hM
        obtain ⟨v, hv⟩ := hPLq.1 M hM
        exact ⟨v, hext1.node? hv⟩
      · exact ConLecheX86.Link.decodeL_ext hext1 hlv
      · show a.lo.toNat + 32 ≤ a.lim.toNat
        have hs' : a.lo.toNat + 331776 ≤ a.lim.toNat := hslack
        lia
      · show a.lo.toNat + 96 ≤ (s.regs.rsp.toBitVec - 40#64 - 8#64).toNat; lia
    case hacc =>
      exact ⟨hacc1.1, hacc1.2.2.1, RdOK.of_wr (hacc1.1.1.sub 56 8 (by lia)), hRacc', harea48⟩
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8#64)
      exact harea48.guard (slack := 0) (by lia)
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of (tierE W K I hI hN) hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; first | exact h14s | assumption | rfl
      · rw [F7.callEntry_r15]; first | exact h15s | assumption | rfl
      · set_option maxRecDepth 65536 in xdropB hm'
    case hret =>
      intro s2 hres2
      have hmodF : (blockFlagsCheck a.a.q.p isRec a.a.q.cls a.fe).run sg1 = .ok ((), sg1) := hres2
      have hdoneN : DoneN (tierE W K I hI hN) a sg1 := by
        show (@checkBlockFlags RState (tierE W K I hI hN).I (qv (tierE W K I hI hN) a) : RM Unit) a.σ
          = .ok ((), sg1)
        rw [TailModel.checkBlockFlags_some (qv (tierE W K I hI hN) a) hfl,
          F7.RM.bind_ok hmod1]
        exact hmodF
      xrun hk
      xcut (Cut.nofl (⟨sg1, x1, phi1, rt1⟩ : GN (tierE W K I hI hN)))
      case pre =>
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨s, hsp, hargs, hacc⟩, ?_, hwf, hgen,
          hrep1, hgeo1, hacc1, hext1, hphi1, hext1_pk, hrt1, hroom1⟩, hdoneN,
          Nest.EnvPfxKeep.of_eq ((congrArg L.img hx1).trans hxEx)⟩
        · dsimp only; rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · exact hdi
        · rfl
        · exact hsi
        · exact h14s
        · exact h15s
        · first | rfl | exact hdf | assumption
        · first | exact hkept | assumption | exact ⟨rfl, rfl, rfl, rfl⟩
        · rw [← h14s]; exact h14
        · rw [← h15s]; exact h15
        · rw [← hsp]; exact hal
      case mem =>
        simp only [ConLecheX86.F2.Prove.F11.Drv.BlockFlagsCheck.bfC, ConLecheX86.F2.Prove.F11.Drv.BlockFlagsCheck.Cells, F7.callEntry_rsp, ConLecheX86.F2.Prove.F7.KCells,
          ConLecheX86.F2.Prove.F7.KView.withEnv, KnotWords, LimitCell, FuelCell, TowerCell, memRegion_zero, G2.isRecSig,
          emp_sepConj, sepConj_emp] at hm
        simp only [FrameM, PW.rest, tierE, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.F2.Prove.F7.KView.withEnv, KnotWords, LimitCell, FuelCell,
          TowerCell, memRegion_zero, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
        rw [← ro_eq hhdrIn, ConLecheX86.WordArrays.wordsRO_split w.p1 hdr 3 (by lia)]
        rw [← junk_join (a := a.lo) (b := s.regs.rsp.toBitVec - 40#64 - 8#64)
              (c := s.regs.rsp.toBitVec - 40#64) (by lia) (by lia),
          show (s.regs.rsp.toBitVec - 40#64).toNat - (s.regs.rsp.toBitVec - 40#64 - 8#64).toNat = 8 by
            lia]
        rw [hdi, hbx, hbp, h12, h13] at hm
        xnorm_at hm
        xnormt
        iterate 8 (try rw [sepConj_pure_left_comm _ (rt1 = a.rt)] at hm)
        obtain ⟨hrteq, hm'⟩ := sat_pure_front hm
        subst hrteq
        simp only [Nat.sub_self, memRegion_zero, emp_sepConj, sepConj_emp]
        xsep hm'

end Proof

end ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail
