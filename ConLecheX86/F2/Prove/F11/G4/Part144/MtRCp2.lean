import ConLecheX86.F2.Prove.F11.G4.Part144.MtCuts
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.Prove.F11.Leaf.StructDomsModel
import ConLecheX86.F2.Prove.F11.G4.Part144.MtRCp2233Give
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P6Model
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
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
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.Part144.MtRCp2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 hiding KAcc KArgs KAt KCells KGeom KImg KRep KView rmC
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy
open_if_ns ConLecheX86.Prove.F11.G4.Part144.MinorTy
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.Part144 ConLecheX86.Prove.F11.G4.Part144.MinorTy

open ConLecheX86.Prove.F11.G4.P6
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P6
open_if_ns ConLecheX86.Prove.F11.G4.Part144.Mt

variable [XHost] (T : TierI)

/-! ## The model's lists -/

/-! ## The room's bytes as cells -/

/-! ## The `all` array, split at the binders -/

/-! ## The room's first record -/

/-- The room's top is not below the one the function started from (the target major's two ways). -/
theorem cp2_rt_le_tmTop {a : IArgs T MtA} {p : ConLecheX86.Prove.F11.G4.Part144.MinorTy.Pre4} (hat : TmAt T a p) :
    a.rt.toNat ≤ (tmTop T a).toNat := by
  by_cases hc : a.a.c < a.a.g.cls.length
  · simp only [tmTop, if_pos hc]
    lia
  · have hout : p.ciA = a.rt ∧ a.rt.toNat + 64 ≤ p.fvsA.toNat ∧
        TmOK p.ci (P1.tmDefaultWords p.ci.ind p.ci.lvls) := by
      simpa only [TmAt, if_neg hc] using hat
    have e64 : (a.rt + 64#64).toNat = a.rt.toNat + 64 :=
      ConLecheX86.Prove.F11.G4.Part144.MinorTy.toNat_add_ofNat (by have := p.fvsA.isLt; lia)
    simp only [tmTop, if_neg hc]
    lia

/-! ## The region -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **The second copy loop**: the hypothesis `ihs[j]` written after the binders, then `ib_close_tele` and
`ret`. -/
theorem r_cp2 {k : Nat} (hk : XInfixAt mtCodeF2 k) (nd : Nat)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (htm : (ConLecheX86.F2.Prove.F11.G4.P1.tmajAtC T nd).Meets 0 (Kraken.Labels.label! "ib_tmaj_at"))
    (hop : (openPisIC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hpd : (ConLecheX86.F2.Prove.F11.G4T.ACallees.piDomsC T nd).Meets 0 (Kraken.Labels.label! "ib_target_pi_doms_with"))
    (hih : (ConLecheX86.F2.Prove.F11.G4.P2.ihPartsIC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_ih_parts"))
    (han : (mkAppNK T nd).Meets 0 (Kraken.Labels.label! "mk_app_n"))
    (hmv : (ConLecheX86.F2.Prove.F11.G4.P1.motVarC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_mot_var"))
    (hap : (mkAppK T.V nd).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hbd : (ConLecheX86.F2.Prove.F11.G4.P1.bindC T).Meets 0 (Kraken.Labels.label! "ib_gen_binders"))
    (hct : (closeTeleIC T nd).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
    (hsl : (spineLenK T nd).Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : (spineFillIC T nd).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hmc : (mkConstK T nd).Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (a : IArgs T MtA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GC T) (j : Nat) :
    (cuts2 T nd a R ra t).Region ((mtC T (nd + 64)).Outcome 0 a R ra t) (.cp2 g j) := by
  xenter hk
  obtain ⟨hcr, hjle, hrcx, hrax, hr8⟩ := hpre
  obtain ⟨hsp, hbx, h12, hbp, hlrec, hihl, hfvl, hbsl, htmat, hglive, hconclL, h14s, h15s, hdf, hkept,
    h14, h15, ⟨s0, hs0, hargs, hacc⟩, hal16, hcdone, hbseq, hrep, hgeo, hka, hext, hphi, hext_pk, hrtle,
    hroom, haddr, hallend⟩ := hcr
  obtain ⟨-, -, -, -, hftop, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (144 + (nd + 64)) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hr0 := s.regs.rsp.toBitVec.isLt
  have hsp' : s.regs.rsp.toBitVec.toNat + 136 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 136) % 2 ^ 64 := by
      rw [hsp, BitVec.toNat_add]; rfl
    lia
  have hts : t.regs.rsp.toBitVec - BitVec.ofNat 64 136 = s.regs.rsp.toBitVec := by
    rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 136) (by lia)
  rw [hts] at hsr hsw
  have harea' : StackArea a.lo t.regs.rsp.toBitVec := harea
  have hareaS : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have h144 := harea'.below (n := 144) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 144 = s.regs.rsp.toBitVec - 8#64 by
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h144
  have halS : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hneedS : a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hlenB : (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s g.bs).length = a.a.x.nF := by rw [List.length_map]; exact hbsl
  have hlenI : (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s g.ihs).length = g.l := by rw [List.length_map]; exact hihl
  have hlLe : g.l ≤ a.a.x.nF := by rw [hlrec]; exact ConLecheX86.Prove.F11.G4.Part144.MinorTy.cp2_recsUpto_length_le a.a.x a.a.x.nF
  obtain ⟨hd1, hd2, hd3, hd4⟩ := id haddr
  have hrtTm := cp2_rt_le_tmTop T htmat
  have hrt64 := g.rt.isLt
  have hallA64 := g.allA.isLt
  have hrtl : g.rt.toNat ≤ a.rl.toNat := hroom.le2
  have hrtAll : a.rt.toNat ≤ g.allA.toNat := by lia
  have hr8n : s.regs.r8.toBitVec.toNat = g.allA.toNat + 4 * a.a.x.nF := by
    rw [hr8]; exact ConLecheX86.Prove.F11.G4.Part144.MinorTy.toNat_add_ofNat (by lia)
  have hrdI : RdOK g.ihsA (4 * g.l) := room_rd T hacc (by lia) (by lia)
  have hwrA : WrOK s.regs.r8.toBitVec (4 * g.l) := room_wr T hacc (by lia) (by lia)
  unfold ConLecheX86.Prove.F11.G4.Part144.MinorTy.SavedSlots ConclSlots ConLecheX86.Prove.F11.G4.Part144.MinorTy.slotLo at hmem ⊢
  simp only [cellsDown, sepConj_emp] at hmem ⊢
  xnorm_at hmem
  xnormt
  xrun hk
  case _ =>
    rename_i hne
    have hne' : s.regs.rcx.toBitVec ≠ s.regs.rbp.toBitVec := by simpa using hne
    have hjlt : j < g.l := by
      rcases Nat.lt_or_ge j g.l with h | h
      · exact h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [hrcx, hbp]; lia)) hne'
    have htkl : (List.take j g.ihs).length = j := by rw [List.length_take]; lia
    have hlenTk : (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s (List.take j g.ihs)).length = j := by rw [List.length_map]; exact htkl
    have hA : g.allA + BitVec.ofNat 64 (4 * (a.a.x.nF + j))
        = s.regs.r8.toBitVec + BitVec.ofNat 64 (4 * j) := by
      rw [hr8, BitVec.add_assoc, BitVec.ofNat_add_ofNat,
        show 4 * a.a.x.nF + 4 * j = 4 * (a.a.x.nF + j) from by lia]
    unfold RoomRecs
    rw [ConLecheX86.Prove.F11.G4.Part144.MinorTy.cp2_all_split g.allA g.bs (List.take j g.ihs) a.a.x.nF _ hbsl, ← hr8, hA,
      show 4 * g.l - 4 * j = 4 + (4 * g.l - 4 * (j + 1)) from by lia,
      memRegion_split (s.regs.r8.toBitVec + BitVec.ofNat 64 (4 * j)) 4 (4 * g.l - 4 * (j + 1))
        (by lia),
      ConLecheX86.Prove.F11.G4.Part144.MinorTy.cp2_memRegion_four (s.regs.r8.toBitVec + BitVec.ofNat 64 (4 * j))]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine ConLecheX86.Prove.F11.G4.Part144.wpS_sepExists fun w0 => ?_
    rw [ConLecheX86.Prove.F11.G4.Part144.MinorTy.cp2_snoc' s.regs.r8.toBitVec (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s (List.take j g.ihs)) w0 j _ hlenTk]
    have hlenSn : (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s (List.take j g.ihs) ++ [w0]).length = j + 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil, hlenTk]
      try lia
    xrun hk
    have hj64 : j + 1 < 2 ^ 64 := by lia
    have hjih : j < g.ihs.length := by lia
    have e4 : BitVec.ofNat 64 (4 * (a.a.x.nF + (j + 1)))
        = BitVec.ofNat 64 (4 * (a.a.x.nF + j)) + BitVec.ofNat 64 4 := by
      rw [BitVec.ofNat_add_ofNat]; congr 1; try lia
    have hA2 : g.allA + BitVec.ofNat 64 (4 * (a.a.x.nF + (j + 1)))
        = s.regs.r8.toBitVec + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 4 := by
      rw [e4, ← BitVec.add_assoc, hA]
    xcut (Cut.cp2 g (j + 1))
    · refine ⟨⟨hsp, hbx, h12, hbp, hlrec, hihl, hfvl, hbsl, htmat, hglive, hconclL, h14s, h15s, hdf, hkept,
        h14, h15, ⟨s0, hs0, hargs, hacc⟩, hal16, hcdone, hbseq, hrep, hgeo, hka, hext, hphi, hext_pk, hrtle,
        hroom, haddr, hallend⟩, by lia, ?_, hrax, hr8⟩
      show (s.regs.rcx.toBitVec + 1#64).toNat = j + 1
      have h1 : (s.regs.rcx.toBitVec + 1#64).toNat = (s.regs.rcx.toBitVec.toNat + 1) % 2 ^ 64 := by
        rw [BitVec.toNat_add]; rfl
      lia
    · rw [hrcx] at hm
      rw [ConLecheX86.Prove.F11.G4.Part144.MinorTy.cp2_u32s_getD g.ihs j hjih, ConLecheX86.Prove.F11.G4.Part144.MinorTy.cp2_set_snoc' (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s (List.take j g.ihs)) w0
          (BitVec.ofNat 32 g.ihs[j]) j hlenTk, ← ConLecheX86.Prove.F11.G4.Part144.MinorTy.cp2_u32s_take_succ g.ihs j hjih] at hm
      unfold ConLecheX86.Prove.F11.G4.Part144.MinorTy.SavedSlots ConclSlots ConLecheX86.Prove.F11.G4.Part144.MinorTy.slotLo RoomRecs
      simp only [cellsDown, sepConj_emp]
      xnormt
      rw [ConLecheX86.Prove.F11.G4.Part144.MinorTy.cp2_all_split g.allA g.bs (List.take (j + 1) g.ihs) a.a.x.nF _ hbsl, ← hr8, hA2]
      xsep hm
    · show g.l - (j + 1) + 1 < g.l - j + 1
      lia
  case _ =>
    rename_i heq
    have hjeq : j = g.l := by rw [← hrcx, ← hbp, heq]
    subst hjeq
    rw [cctRO_eq]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine ConLecheX86.Prove.F11.G4.Part144.wpS_sepExists fun cw => ?_
    simp only [CctROw, sepConj_assoc, sepConj_pure_left_comm]
    refine ConLecheX86.Prove.F11.G4.Part144.wpS_pure fun hcct => ?_
    obtain ⟨hcok, hrd, hrdk⟩ := hcct
    rw [pure_sepConj_of_true ⟨hcok, hrd, hrdk⟩]
    match cw, hcok.len with
    | [cw0, cw1, cw2], _ =>
      simp only [pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp]
      have hrdX : RdOK a.a.X 24 := hrd
      rw [← h12] at hrd
      rw [← h12, ConLecheX86.Prove.F11.G4.Part144.pointsTo64RO_halves]
      have hn : (BitVec.extractLsb' 32 32 cw0).toNat = a.a.x.nF := by
        first
        | exact hcok.nf
        | simpa [BitVec.extractLsb', hi32] using hcok.nf
      have hlt := (BitVec.extractLsb' 32 32 cw0).isLt
      xrun hk
      have hwf : g.σ.store.WF := hrep.1.wf
      have hbslive : ∀ b ∈ g.bs, LiveE g.σ.store b := by
        intro b hb
        rw [hbseq, List.mem_map] at hb
        obtain ⟨f, hf, rfl⟩ := hb
        exact ConLecheX86.Prove.F11.Leaf.StructDoms.fvarTy_live hwf (hglive.2.1 f hf)
      have hliveAll : ∀ h ∈ g.bs ++ g.ihs, LiveE g.σ.store h := by
        intro h hh
        rcases List.mem_append.1 hh with h1 | h1
        · exact hbslive h h1
        · exact hglive.2.2.2.1 h h1
      have h32all : ∀ h ∈ g.bs ++ g.ihs, h < 2 ^ 32 :=
        fun h hh => ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 (hliveAll h hh)
      have hd32 : a.a.d + 2 * a.a.x.nF < 2 ^ 32 := hargs.2.2.1.2.2.2.2.1
      have hconcl : LiveE g.σ.store g.concl := hconclL
      have hlen32 : a.a.x.nF + g.l < 2 ^ 32 := by lia
      have hconcl32 : (g.concl : Nat) < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hconcl
      have htk : List.take g.l g.ihs = g.ihs := by rw [← hihl]; simp
      rw [htk]
      have hrdAll : RdOK g.allA (4 * (a.a.x.nF + g.l)) := room_rd T hacc (by lia) (by lia)
      have hraG : IbRoomAcc a.S g.rt a.rl :=
        ⟨hra.1, hra.2.1, hra.2.2.1, room_wr T hacc hrtle (by lia)⟩
      xcallIL (fun _ _ _ _ _ => SepProp.NoRO.memRegion _ _) hct with
        (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
          ⟨g.allA, g.bs ++ g.ihs, a.a.d, g.concl⟩⟩ : IArgs T CtA)
        (IbList g.allA (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s (g.bs ++ g.ihs)))
        (ConLecheX86.Prove.F9.pointsToWords32RO g.allA (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s (g.bs ++ g.ihs)))
        SepProp.emp (frame := F1)
      case hl => exact lends_words32 _ _
      case hx =>
        rw [sepConj_emp]
        have hrdarr : RdOK g.allA (4 * (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s (g.bs ++ g.ihs)).length) := by
          rw [List.length_map, List.length_append, hbsl, hihl]; exact hrdAll
        show _ ⊢ HsRO g.allA (g.bs ++ g.ihs)
        delta HsRO
        exact SepProp.entails_trans
          (SepProp.pure_intro (φ := List.map BitVec.toNat (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s (g.bs ++ g.ihs)) = g.bs ++ g.ihs ∧
            RdOK g.allA (4 * (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s (g.bs ++ g.ihs)).length)) ⟨ConLecheX86.Prove.F11.G4.Part144.MinorTy.cp2_mapid _ h32all, hrdarr⟩)
          (SepProp.sepExists_intro
            (P := fun vs => ⌜List.map BitVec.toNat vs = g.bs ++ g.ihs ∧
              RdOK g.allA (4 * vs.length)⌝ ∗ ConLecheX86.Prove.F9.pointsToWords32RO g.allA vs)
            (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s (g.bs ++ g.ihs)))
      case hdup =>
        rw [sepConj_emp]
        exact SepProp.entails_refl _
      case hmem =>
        rw [sepConj_emp]
        delta IAt
        dsimp only
        xent
      case h14 => show s.regs.r14.toBitVec = a.S; rw [h14s]; exact h14
      case h15 => show s.regs.r15.toBitVec = a.B; rw [h15s]; exact h15
      case hregs =>
        refine ⟨?_, ?_, ?_, ?_, ?_, hconcl, hliveAll⟩
        · exact hrax
        · rw [List.length_append, hbsl, hihl]
          show (s.regs.rbp.toBitVec + BitVec.setWidth 64 (BitVec.extractLsb' 32 32 cw0)).toNat
            = a.a.x.nF + g.l
          rw [BitVec.toNat_add, BitVec.toNat_setWidth,
            Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))]
          lia
        · show (BitVec.ofNat 64 a.a.d).toNat = a.a.d
          rw [BitVec.toNat_ofNat]; lia
        · show (BitVec.setWidth 64 (BitVec.ofNat 32 g.concl)).toNat = g.concl
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hconcl32,
            Nat.mod_eq_of_lt (Nat.lt_trans hconcl32 (by decide))]
        · rw [List.length_append, hbsl, hihl]; exact hlen32
      case hrep => exact hrep
      case htop => exact Nat.le_trans hphi hftop
      case hlo => exact hlim
      case hneed => show a.lo.toNat + nd + 8 ≤ _; exact hneedS
      case hroom => exact hroom
      case hacc => exact hka
      case hracc => exact hraG
      case hxacc => trivial
      case harea => exact hareaS
      case hal => exact halS
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14s
        · rw [F7.callEntry_r15]; exact h15s
        · exact ConLecheX86.Prove.F11.G4.Part144.MinorTy.cp2_end_any hm' (by xent)
      case hret =>
        intro s1 v1 σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
        have hv132 : (v1 : Nat) < 2 ^ 32 :=
          ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hres1.2
        have hraxw : ∀ x : BitVec 64, x.toNat = v1 →
            (BitVec.setWidth 64 (BitVec.setWidth 32 x)).toNat = v1 := by
          intro x hx
          rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hx, Nat.mod_eq_of_lt hv132,
            Nat.mod_eq_of_lt (Nat.lt_trans hv132 (by decide))]
        have hgeoA : IGeom T a.x x1 := by
          first
            | exact ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1
            | exact ⟨hgeo.1.trans hgeo1.1, T.V.tGeom_trans hgeo.2.1 hgeo1.2.1,
                hgeo1.2.2.1.trans hgeo.2.2.1, T.V.keptGeom_trans hgeo.2.2.2 hgeo1.2.2.2⟩
        have hextA : a.σ.store.Ext σ1.store := hext.trans hext1
        xrun hk
        xcut (Cut.ret { g.toGH with σ := σ1, x := x1, φ := φ1, rt := rt1 } (some v1))
        · refine ⟨?_, ?_, ?_, ?_, ?_, ⟨s0, hs0, hargs, hacc⟩, ⟨?_, hres1.2⟩, ?_,
            hrep1, hgeoA, hka1, hextA, Nat.le_trans hφ1 hphi,
            ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk, Nat.le_trans hrtle hrt1, hroom1⟩
          · first
              | exact hsp.symm
              | (show s.regs.rsp.toBitVec + 136#64 = t.regs.rsp.toBitVec; exact hsp.symm)
          · first | exact h14s | (show s.regs.r14 = t.regs.r14; exact h14s)
          · first | exact h15s | (show s.regs.r15 = t.regs.r15; exact h15s)
          · first | rfl | exact hdf
          · exact hkept
          · exact hraxw _ hres1.1
          · exact hcdone v1 σ1 hM1
        ·
          have hAllEndN : (g.allA + BitVec.ofNat 64 (4 * (a.a.x.nF + g.l))).toNat
              = g.allA.toNat + 4 * (a.a.x.nF + g.l) := ConLecheX86.Prove.F11.G4.Part144.MinorTy.toNat_add_ofNat (by lia)
          have hrt1' : g.rt.toNat ≤ rt1.toNat := hrt1
          unfold ConLecheX86.Prove.F11.G4.Part144.MinorTy.SavedSlots
          simp only [IAt] at hm
          rw [h12] at hm hrd
          exact cp2_ret_mem (T := T) (a := a) (p := g.toPre4) (l := g.l) (bs := g.bs) (ihs := g.ihs)
            (sp := s.regs.rsp.toBitVec) (X := a.a.X) (allA := g.allA) (rt0 := g.rt) (rt1 := rt1)
            (x := a.a.x) (cw0 := cw0) (cw1 := cw1) (cw2 := cw2)
            hcok hrd hrdk haddr htmat hihl hlLe hbsl hrtAll hallend hrt1 hm
        · show 0 < g.l - g.l + 1
          lia

end ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy
