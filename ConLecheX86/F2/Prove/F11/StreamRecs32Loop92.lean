import ConLecheX86.F2.Prove.F11.StreamRecsCheck
import ConLecheX86.F2.Prove.F11.G4.RecsIC32283
import ConLecheX86.Prove.F11.StreamNested3292
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamRulesShape
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.StreamRecs32Loop
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.StreamRecsCheck
open ConLecheX86.Prove.F11.StreamRecsCheckCode (code code_eq_text)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F11.StreamNested32 (dup32 merge32)

set_option linter.unusedSectionVars false

/-- **A give-up keeps a frame of several atoms whole**: everything but `F` is dropped. -/
theorem keep_frame {P F G : SepProp} {m : Mem 64} (h : P ⊢ F ∗ G) (hm : m ⊨ P) : m ⊨ anyHeap ∗ F :=
  give_up_mem G (SepProp.entails_trans h (fun _ hh => (sepConj_comm F G) ▸ hh)) hm

variable [XHost] (T : TierI) (FR32 : Store → RO → Dgen.RO32 → BitVec 64 → TargetMajor → Nat → Prop)

set_option maxHeartbeats 8000000 in
/-- **The loop region of `ib_stream_recs_check` at the u32 chunks.** `StreamRecsCheck.r_loop`'s statement at
the predicate `fun st R m M rP => FR32 st R R32 m M rP` and the frame `Dgen.ROCells32 R32 ∗ R`, from the callee
`ib_stream_nested_ok` at `nestedOkIC32 T FR32 nn` and the chunks' readability `hro32`. At `a := oldArgs T x` and
`R32 := x.a.R32` it is `StreamRecs3277.recs32_meets_of_loop`'s `hloop`. -/
theorem r_loop32 {k : Nat} (hk : XInfixAt code k) (nd nn nt : Nat) (hnd : 64 + nn ≤ nd ∧ 64 + nt ≤ nd)
    (hS : StreamRulesShape.rsC.Meets 0 (Kraken.Labels.label! "ib_stream_rules_shape"))
    (hN : (nestedOkIC32 T FR32 nn).Meets 0 (Kraken.Labels.label! "ib_stream_nested_ok"))
    (hT : (recTyIC T nt).Meets 0 (Kraken.Labels.label! "ib_rec_ty_check"))
    (hFR : ∀ st st' R R32 m M n, st.Ext st' → FR32 st R R32 m M n → FR32 st' R R32 m M n)
    (shw ow : List (BitVec 64)) (a : IArgs T RecsArgs) (hrin : RecsAt a.a.R a.a.sh a.a.o a.a.rcs a.a.gs shw ow)
    (R32 : Dgen.RO32) (hro32 : Dgen.ROAcc32 R32)
    (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T (fun st R m M rP => FR32 st R R32 m M rP) nd shw ow a (Dgen.ROCells32 R32 ∗ R) ra t).Region
      ((recsCheckIC T (fun st R m M rP => FR32 st R R32 m M rP) nd).Outcome 0 a (Dgen.ROCells32 R32 ∗ R) ra t) (.loop g) := by
  xenter hk
  obtain ⟨hregs, hilt, hdone⟩ := hpre
  obtain ⟨htsp, hrbx, hrbp, hr12, hile, h14, h15, hdf, hkept, hSa, hBa, ⟨s0, hs0, hargs, hacc⟩, hal, hrep, hgeo,
    hka, hext, hφ, hext_pk, hrt, hroom⟩ := id hregs
  obtain ⟨-, -, ⟨-, -, -, hlR, hlG, hdnG, hFRa⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, hxa, harea⟩ := id hacc
  rw [hs0] at hneed harea
  obtain ⟨hinS, hlS, hnR, hRs, hinO, hlO, hnG, hOe⟩ := hrin
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    omega
  have hts : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (by omega)
  rw [hts] at hsr hsw
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 64) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega]
      at this
  have hiR : g.i < a.a.rcs.length := by simp only [nP] at hilt; omega
  have hiG : g.i < a.a.gs.length := by simp only [nP] at hilt; omega
  have hxa' : ROAcc a.a.R := hxa
  obtain ⟨e, rws, hinE, hel, hty, hmi, hrp, hnr, hisk, hinRW, hrules⟩ := hRs g.i hiR
  obtain ⟨oe, rhw, hinOE, hoel, hoty, hlps, htm, hinRH, hu32, hlen⟩ := hOe g.i hiG
  obtain ⟨tw, cw, hinTW, htwl, hmemb, hnc, hinCW, hcs⟩ := id htm
  have hinOE0 := hinOE
  rw [← hrbx] at hinE
  rw [← hrbp] at hinOE
  have he6 : e.length = 6 := hel
  have ho4 : oe.length = 4 := hoel
  have ht8 : tw.length = 8 := htwl
  have hrdE := roAcc_rd hxa' hinE
  have hrdO := roAcc_rd hxa' hinOE
  have hrdT := roAcc_rd hxa' hinTW
  have hrdR := roAcc_rd hxa' hinRW
  have hrdC := roAcc_rd hxa' hinCW
  delta FrameM
  rw [← ro_eq hinE, ← ro_eq hinOE, ← ro_eq hinTW, ← ro_eq hinRW, ← ro_eq hinCW]
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion a.lo ((s.regs.rsp.toBitVec - 8#64).toNat - a.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub]
  have hFRi : FR32 g.σ.store a.a.R R32 (oeTmaj oe) a.a.gs[g.i].2.1 a.a.rcs[g.i].rP :=
    hFR _ _ _ _ _ _ _ hext (hFRa g.i hiR hiG oe hinOE0 hoel)
  have hlive := rcLive_ext hext (hlR _ (List.getElem_mem hiR))
  have hglive := gLive_ext hext (hlG _ (List.getElem_mem hiG))
  xrun hk
  xcallHe hS with (⟨a.a.rcs[g.i], a.a.gs[g.i].2.1, s.regs.rbx.toBitVec, e, oe.getD 2 0#64, tw, rws, cw⟩ :
      StreamRulesShape.Args) (frame := F0)
  case hd => decide
  case hmem =>
    rw [hsplit]
    dsimp only [StreamRulesShape.rsC, Reg64s.get64]
    simp only [memRegion_zero]
    xent
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => first | rfl | exact hdf
  case hargs => exact ⟨rfl, rfl, hel, htwl, hnr, hrules, hnc, hcs⟩
  case hacc => exact ⟨hrdE, hrdT, hrdR, hrdC⟩
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea' (by have := harea'.1; omega)
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · exact keep_frame (by xent) hm'
  case hret =>
    intro s1 hshape
    dsimp only [StreamRulesShape.rsC, Reg64s.get64]
    simp only [memRegion_zero, emp_sepConj]
    xrun hk
    xcallI hN with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
        ⟨⟨a.a.R, s.regs.rbx.toBitVec, oe.getD 2 0#64, a.a.rcs[g.i], a.a.gs[g.i].2.1⟩, R32⟩⟩ :
          IArgs T NestedArgs32)
        (frame := F1)
    case hmem =>
      delta IAt
      dsimp only
      rw [hsplit]
      exact SepProp.entails_trans (dup32 (R32 := R32) (by xent)) (by xent)
    case h14 => rw [h14]; exact hSa
    case h15 => rw [h15]; exact hBa
    case hregs =>
      refine ⟨rfl, rfl, ?_, htm, hFRi, hlive⟩
      show RsIn a.a.R s.regs.rbx.toBitVec a.a.rcs[g.i]
      rw [hrbx]; exact hRs _ hiR
    case hrep => exact hrep
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nn + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hroom => exact hroom
    case hacc => exact hka
    case hracc => exact hra.mono hrt hroom.le2
    case hxacc => exact ⟨hxa, hro32⟩
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · exact keep_frame (by xent) hm'
    case hret =>
      intro s2 v σ1 x1 φ1 rt1 hM1 hv1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
      have hv1' : s2.regs.rax.toBitVec.toNat = v.toNat := hv1
      have hty' : (BitVec.setWidth 32 (e.getD 0 0#64 >>> 32)).toNat = a.a.rcs[g.i].cvR.type := hty
      have hoty' : (BitVec.setWidth 32 (oe.getD 0 0#64 >>> 32)).toNat = a.a.gs[g.i].1.type := hoty
      delta IAt
      dsimp only
      xrun hk
      ·
        xend
        refine ConLecheX86.F2.Prove.F11.ibC.out_end T GiveUp.reject h14 h15 (by first | rfl | exact hdf) hkept ?_
        exact keep_frame (by xent) hm
      ·
        have hne : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
        have heq : BitVec.setWidth 32 (e.getD 0 0#64 >>> 32) = BitVec.setWidth 32 (oe.getD 0 0#64 >>> 32) := by
          assumption
        have hvt : v = true := by
          cases v
          · exfalso
            have h0 : s2.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hv1']; rfl)
            rw [h0] at hne; cases hne
          · rfl
        subst hvt
        have htyeq : a.a.rcs[g.i].cvR.type = a.a.gs[g.i].1.type := by rw [← hty', ← hoty', heq]
        have hd := ConLecheX86.F2.Prove.F11.StreamRecsCheck.Done.nested hiR hiG hdone hshape hM1
        xcut (.rules ⟨g.i, σ1, x1, φ1, rt1⟩)
        · exact ⟨regs_mv T _ hregs rfl hrbx hrbp hr12 hile rfl rfl (by first | rfl | exact hdf) hkept hrep1 hgeo1
            hka1 hext1 hφ1 hext1_pk hrt1 hroom1, hilt, hiR, hiG, hd.trans (compare_eq _ _ _ _ htyeq)⟩
        · delta FrameM
          dsimp only
          rw [← junk_join hrt hrt1, ← ro_eq hinE, ← ro_eq hinOE, ← ro_eq hinTW, ← ro_eq hinRW, ← ro_eq hinCW]
          have hm2 := SepProp.Satisfies.mono (merge32 (R32 := R32) (by xent)) hm
          xsep hm2
        all_goals omega
      ·
        have hne : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
        have hneq : (BitVec.setWidth 32 (e.getD 0 0#64 >>> 32) ==
            BitVec.setWidth 32 (oe.getD 0 0#64 >>> 32)) = false := by assumption
        have hvt : v = true := by
          cases v
          · exfalso
            have h0 : s2.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hv1']; rfl)
            rw [h0] at hne; cases hne
          · rfl
        subst hvt
        have htyne : a.a.rcs[g.i].cvR.type ≠ a.a.gs[g.i].1.type := by
          intro h
          have h' : BitVec.setWidth 32 (e.getD 0 0#64 >>> 32) = BitVec.setWidth 32 (oe.getD 0 0#64 >>> 32) :=
            BitVec.eq_of_toNat_eq (by rw [hty', hoty', h])
          rw [h'] at hneq; simp at hneq
        have hd := ConLecheX86.F2.Prove.F11.StreamRecsCheck.Done.nested hiR hiG hdone hshape hM1
        have hmi' : (BitVec.setWidth 32 (e.getD 1 0#64)).toNat = a.a.rcs[g.i].mI := hmi
        have hmi32 := (BitVec.setWidth 32 (e.getD 1 0#64)).isLt
        xcallI hT with (⟨a.S, a.B, a.fe, x1, σ1, φ1, a.lo, a.lim, a.rb, rt1, a.rl,
            ⟨a.a.R, a.a.mode, oe.getD 1 0#64, a.a.gs[g.i].1.levelParams, a.a.rcs[g.i].mI + 1,
              a.a.rcs[g.i].cvR.type, a.a.gs[g.i].1.type⟩⟩ : IArgs T RecTyArgs) (frame := F2)
        case hmem =>
          delta IAt
          dsimp only
          xent
        case h14 => rw [h14]; exact hSa
        case h15 => rw [h15]; exact hBa
        case hregs =>
          refine ⟨rfl, ?_, ?_, ?_, (rcLive_ext hext1 hlive).1, (gLive_ext hext1 hglive).1, hlps,
            decNs_isSome_ext (ConLecheX86.Model.Store.Ext.trans hext hext1) (hdnG _ (List.getElem_mem hiG))⟩
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 1 0#64 >>> 0)) + 1#64).toNat = _
            rw [BitVec.ushiftRight_zero, BitVec.toNat_add, BitVec.toNat_setWidth,
              Nat.mod_eq_of_lt (Nat.lt_trans hmi32 (by decide)), hmi']
            simp only [BitVec.toNat_ofNat]
            omega
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 0 0#64 >>> 32))).toNat = _
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]; exact hty'
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 (oe.getD 0 0#64 >>> 32))).toNat = _
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]; exact hoty'
        case hrep => exact hrep1
        case htop => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
        case hlo => exact hlim
        case hneed => show a.lo.toNat + nt + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
        case hroom => exact hroom1
        case hacc => exact hka1
        case hracc => exact hra.mono (Nat.le_trans hrt hrt1) hroom1.le2
        case hxacc => exact hxa
        case harea => exact harea'
        case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
          · rw [F7.callEntry_r14]; exact h14
          · rw [F7.callEntry_r15]; exact h15
          · exact keep_frame (by xent) hm'
        case hret =>
          intro s3 v σ2 x2 φ2 rt2 hM2 _ hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2
          cases v
          delta IAt
          dsimp only
          xrun hk
          xcut (.rules ⟨g.i, σ2, x2, φ2, rt2⟩)
          · exact ⟨regs_mv T _ hregs rfl hrbx hrbp hr12 hile rfl rfl (by first | rfl | exact hdf) hkept hrep2
              (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1 hgeo2) hka2 (ConLecheX86.Model.Store.Ext.trans hext1 hext2) (Nat.le_trans hφ2 hφ1) (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)
              (Nat.le_trans hrt1 hrt2) hroom2, hilt, hiR, hiG, hd.trans (compare_ne _ _ _ _ _ htyne hM2)⟩
          · delta FrameM
            dsimp only
            rw [← junk_join (Nat.le_trans hrt hrt1) hrt2, ← junk_join hrt hrt1, ← ro_eq hinE, ← ro_eq hinOE,
              ← ro_eq hinTW, ← ro_eq hinRW, ← ro_eq hinCW]
            have hm2 := SepProp.Satisfies.mono (merge32 (R32 := R32) (by xent)) hm
            xsep hm2
          all_goals omega

end ConLecheX86.F2.Prove.F11.StreamRecs32Loop
