import ConLecheX86.F2.Prove.F11.DreadReadAux
import ConLecheX86.F2.Prove.F11.ClassOfMotiveVar
import ConLecheX86.F2.Prove.F11.Code.IbClassRead
import ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor
import ConLecheX86.F2.Prove.F11.DreadCallees
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ConLecheX86.F2.Prove.F11.Dread.ReadProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread

open ConLecheX86.F2.Prove.F11.Dread.ReadModel
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dread
open ConLecheX86.F2.Prove.F11.Code.IbClassRead (code)

variable (T : TierI) [XHost]

theorem lp_end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

theorem lp_end_of {F : SepProp} {ra : Int64} {t t' st : MachineData} {pc : Int64} (x : IArgs T ReadArgs)
    (nd : Nat) (h : ConLecheX86.Prove.Exit.GiveUpAt t' pc st) (h14 : t'.regs.r14 = t.regs.r14)
    (h15 : t'.regs.r15 = t.regs.r15) (hk : Kept t t') (hm : st.dmem ⊨ anyHeap ∗ F) :
    (readC T nd).Outcome 0 x F ra t ⟨st, pc⟩ := by
  unfold readC; rw [ibWC_outcome]; exact ConLecheX86.F2.Prove.F11.ibC.out_end_of T h h14 h15 hk hm

theorem lp_live_ne {st : Store} {h : Handle} (hwf : st.WF) (hl : LiveE st h) : h ≠ 0 := by
  obtain ⟨v, hv⟩ := hl.node
  have := (handle_bounds hwf hv).1
  exact Nat.pos_iff_ne_zero.mp this

theorem lp_sw (n : Nat) : BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd n (by decide)

/-- The opener's new bytes folded into the rest of the room's new bytes. -/
theorem lp_fold {RC r r' : BitVec 64} {vs : List (BitVec 32)} {m n : Nat} (hA : RC.toNat + 4 * m ≤ r.toNat)
    (hlen : vs.length = n) (hr' : r'.toNat = r.toNat + round8 (4 * n)) :
    memRegion (RC + BitVec.ofNat 64 (4 * m)) (r.toNat - RC.toNat - 4 * m) ∗ IbList r vs ∗
      memRegion (r + BitVec.ofNat 64 (4 * n)) (round8 (4 * n) - 4 * n) ⊢
    memRegion (RC + BitVec.ofNat 64 (4 * m)) (r'.toNat - RC.toNat - 4 * m) := by
  have hr8 := le_round8 (4 * n)
  have hlt := r'.isLt
  have hA' : (RC + BitVec.ofNat 64 (4 * m)).toNat = RC.toNat + 4 * m := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := RC.isLt
    rw [Nat.mod_eq_of_lt (by lia : 4 * m < 2 ^ 64), Nat.mod_eq_of_lt (by lia)]
  have e1 : IbList r vs ⊢ memRegion r (4 * n) := by
    have := words32_region r vs (by lia)
    rw [hlen] at this; exact this
  refine entails_trans (sepConj_mono_right (sepConj_mono_left e1)) ?_
  refine entails_trans (sepConj_mono_right (region_join r _ (4 * n) _ ?_ ?_)) ?_
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia : 4 * n < 2 ^ 64),
      Nat.mod_eq_of_lt (by lia)]
  · lia
  refine entails_trans (region_join _ r _ _ ?_ ?_) ?_
  · rw [hA']; lia
  · rw [hA']; lia
  rw [show r.toNat - RC.toNat - 4 * m + (4 * n + (round8 (4 * n) - 4 * n)) = r'.toNat - RC.toNat - 4 * m by
    lia]
  exact entails_refl _

/-- The RD's cells, the room's new bytes and the slots: `readOut` of `some ⟨sls, cs⟩`. -/
theorem lp_readOut (o SA M RC rt r' : BitVec 64) (sls : List ClassSlot) (Ps : List (BitVec 64)) (cs : List Nat)
    (h1 : rt.toNat ≤ SA.toNat) (h2 : RC.toNat + 4 * cs.length ≤ r'.toNat) (h3 : (motPosOf sls).length < 2 ^ 32)
    (h4 : ∀ c ∈ cs, c < 2 ^ 32) (hps : Ps.length = sls.length) (hm : M.toNat = SA.toNat + 24 * sls.length)
    (hmw : M.toNat + round8 (4 * sls.length) ≤ RC.toNat) (hn : sls.length < 2 ^ 32) :
    RdCells o sls.length (motPosOf sls).length SA RC ∗ memRegion rt (SA.toNat - rt.toNat) ∗
      (slotArr SA sls Ps ∗ IbList M (u32s (motPosOf sls)) ∗
        memRegion (M + BitVec.ofNat 64 (4 * (motPosOf sls).length))
          (round8 (4 * sls.length) - 4 * (motPosOf sls).length) ∗
        chunks sls Ps (M + BitVec.ofNat 64 (round8 (4 * sls.length))) RC) ∗
      IbList RC (u32s cs) ∗ memRegion (RC + BitVec.ofNat 64 (4 * cs.length)) (r'.toNat - RC.toNat - 4 * cs.length)
    ⊢ readOut o (some ⟨sls, cs⟩) rt r' := by
  unfold readOut
  refine Entails.sepExists_right SA (Entails.sepExists_right M (Entails.sepExists_right RC ?_))
  dsimp only
  rw [pure_sepConj_of_true ⟨h1, h2, h3, h4⟩]
  refine sepConj_mono_right (sepConj_mono_right (sepConj_mono_left ?_))
  unfold SlotsReg
  refine Entails.sepExists_right Ps ?_
  rw [pure_sepConj_of_true ⟨hps, hm, hmw, hn⟩]
  exact entails_refl _

set_option maxHeartbeats 8000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) {no nd : Nat} (hno : no + 112 ≤ nd)
    (hop : (openPisC T no).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (x : IArgs T ReadArgs) (R : SepProp) (ra : Int64) (t : MachineData) (L : Lp) (cs : List Nat) (σj : RState)
    (xj : KImg T.V) (φj : Nat) (rtj : BitVec 64) :
    (cuts T nd x R ra t).Region ((readC T nd).Outcome 0 x R ra t) (.loop L cs σj xj φj rtj) := by
  xenter hk
  obtain ⟨hb, hst, hok, ⟨hbp, hbx, h13, h12⟩, hcs, hcs32, hrc, hmR⟩ := hpre
  have hfix := hb.fix
  have hsp := hb.rsp
  have hneed := hfix.need
  obtain ⟨hdi0, hsi0, hlen, hK, hNR, hNP, hMs, ⟨hrsl, hRs⟩, hlive⟩ := hfix.regs
  obtain ⟨hapa, hams, hars, hwout⟩ := hfix.xacc
  have hnR32 : x.a.p.recs.length < 2 ^ 32 := by rw [← hNR]; exact BitVec.isLt _
  obtain ⟨hsr, hsw⟩ := hfix.area.guard (slack := 104) (by lia)
  rw [← hsp] at hsr hsw
  xrun hk
  case h.hf =>
    rename_i hne
    have hj : cs.length < x.a.p.recs.length := by
      have h1 := beq_eq_false_iff_ne.1 hne
      have : s.regs.rbp.toBitVec.toNat ≠ 0 := fun h => h1 (BitVec.eq_of_toNat_eq (by simpa using h))
      lia
    have hQ : LoopMem T x t ra R L cs xj φj rtj s.regs.rsp.toBitVec ⊢ (shRecs x.a.hdr ↦₆₄ᵣ* x.a.rs) ∗ ?F := by
      simp only [LoopMem, XC]; xent
    have hj8 : (s.regs.rbx.toBitVec + 8#64 - shRecs x.a.hdr).toNat = 48 * cs.length + 8 := by
      rw [hbx]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have hj4 : (s.regs.rbx.toBitVec + 4#64 - shRecs x.a.hdr).toNat = 48 * cs.length + 4 := by
      rw [hbx]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have r1 := MemRd.of_words64RO_in_at (w := .W32) hQ hj8 (by simp [Width.bytes]; lia) (by lia)
    have r2 := MemRd.of_words64RO_in_at (w := .W32) hQ hj4 (by simp [Width.bytes]; lia) (by lia)
    have a1 : RdOK (s.regs.rbx.toBitVec + 8#64) 4 := hars.within (by rw [hj8]; lia)
    have a2 : RdOK (s.regs.rbx.toBitVec + 4#64) 4 := hars.within (by rw [hj4]; lia)
    rw [show (48 * cs.length + 8) / 8 = 6 * cs.length + 1 by lia,
      show (48 * cs.length + 8) % 8 = 0 by lia] at r1
    rw [show (48 * cs.length + 4) / 8 = 6 * cs.length by lia,
      show (48 * cs.length + 4) % 8 = 4 by lia] at r2
    xrun hk
    have hrc0 : (x.a.p.recs.drop cs.length) = x.a.p.recs[cs.length] :: x.a.p.recs.drop (cs.length + 1) :=
      List.drop_eq_getElem_cons hj
    have h104 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
      rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have hmI := (hRs _ hj).2.1
    have hty := (hRs _ hj).1
    simp only [lo32, hi32, BitVec.toNat_setWidth] at hmI hty
    have hroomj := hst.room
    xcallI hop with (⟨x.S, x.B, x.fe, xj, σj, φj, x.lo, x.lim, x.rb, rtj, x.rl,
        ⟨x.a.p.recs[cs.length].mI + 1, x.a.p.recs[cs.length].cvR.type, 0⟩⟩ : IArgs T OpenArgs) (frame := F1)
    case hmem =>
      simp only [IAt, LoopMem, XC]
      xent
    case h14 => show s.regs.r14.toBitVec = x.S; rw [hb.r14]; exact hfix.S
    case h15 => show s.regs.r15.toBitVec = x.B; rw [hb.r15]; exact hfix.B
    case hregs =>
      refine ⟨?_, ?_, rfl, (hlive _ (List.getElem_mem hj)).ext hst.ext⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (x.a.rs.getD (6 * cs.length + 1) 0#64 >>> 0)) + 1#64).toNat = _
        simp only [BitVec.ushiftRight_zero, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        lia
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (x.a.rs.getD (6 * cs.length) 0#64 >>> 32))).toNat = _
        simp only [BitVec.toNat_setWidth]
        lia
    case hrep => exact hst.rep
    case htop => exact Nat.le_trans hst.φle hfix.top
    case hlo => exact hfix.slack
    case hneed => show x.lo.toNat + no + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hroom => exact hroomj
    case hacc => exact hst.acc
    case hracc => exact racc_mono hfix.racc hst.rt hroomj.le2
    case hxacc => trivial
    case harea =>
      have := hfix.area.below (n := 112) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        at this
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; have := hfix.al; lia
    case hdf => exact hb.df
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (lp_end_of T x nd (st := s') hg' ?_ ?_ hb.kept ?_))
      · rw [F7.callEntry_r14]; exact hb.r14
      · rw [F7.callEntry_r15]; exact hb.r15
      · exact lp_end_any hm' (by xent)
    case hret =>
      intro s1 v σ' x' φ' rt' hm1 hres1 hrep1 hgeo1 hacc1 hext1 hφ1 hext1_pk hrt1 hroom1
      simp only [IAt]
      rcases v with _ | ⟨fvs, concl⟩
      ·
        simp only [openOut]
        simp only [sepConj_assoc]
        simp only [sepConj_pure_left_comm]
        refine wpS_pureL fun hrt' => ?_
        subst hrt'
        have h0 : s1.regs.rax.toBitVec.toNat = 0 := hres1
        xrun hk
        · xcut (.none σ' x' φ' rt')
          · refine ⟨⟨hsp, by first | rfl | exact hb.df, hb.kept, hb.r14, hb.r15, hfix⟩,
              ⟨hrep1, ConLecheX86.F2.Prove.F11.IGeom.trans T hst.geo hgeo1, hacc1, hst.ext.trans hext1, Nat.le_trans hφ1 hst.φle, (ConLecheX86.F2.Prove.F7.KPadsKept.trans (hst.ext) hext1 hst.ext_pk hext1_pk), hst.rt,
                hroom1⟩, ?_⟩
            letI : IndCtx RState := T.I
            rw [hmR, hrc0]; exact readRest_cons_none (by lia) hm1
          · try dsimp only at hm
            refine SepProp.Satisfies.mono (SepProp.entails_trans ?_
              (loopMem_none T x t ra R L cs x' φ' rt' s.regs.rsp.toBitVec hok hcs hrc)) hm
            simp only [LoopMem, XC]
            xent
          · lia
        · rename_i hnz
          exfalso
          have : s1.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq h0
          simp [this] at hnz
      · simp only [openOut]
        simp only [sepConj_assoc]
        simp only [sepConj_pure_left_comm]
        refine wpS_pureL fun ⟨hdx1, hfl, hrt', hf32⟩ => ?_
        obtain ⟨hrax1, hlc, hfv⟩ := hres1
        have hrax1' : s1.regs.rax.toBitVec.toNat = concl := hrax1
        have hc0 : concl ≠ 0 := lp_live_ne hrep1.1.wf hlc
        have hc32 : concl < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hlc
        have hrtj : rtj.toNat ≤ rt'.toNat := hrt1
        have hrt'' : rt'.toNat = rtj.toNat + round8 (4 * (x.a.p.recs[cs.length].mI + 1)) := hrt'
        xrun hk
        · rename_i hz
          exfalso
          have := congrArg BitVec.toNat hz
          rw [hrax1'] at this
          exact hc0 this
        · rename_i hnz
          have hf := @fvarHead_run RState T.I σ' (by rw [T.store_eq]; exact hrep1.1.wf) concl
            (by rw [T.store_eq]; exact hlc) hc32
          rw [T.store_eq] at hf
          xcut (.hd L cs σ' x' φ' rt' concl)
          · refine ⟨⟨hsp, by first | rfl | exact hb.df, hb.kept, hb.r14, hb.r15, hfix⟩,
              ⟨hrep1, ConLecheX86.F2.Prove.F11.IGeom.trans T hst.geo hgeo1, hacc1, hst.ext.trans hext1, Nat.le_trans hφ1 hst.φle, (ConLecheX86.F2.Prove.F7.KPadsKept.trans (hst.ext) hext1 hst.ext_pk hext1_pk),
                Nat.le_trans hst.rt hrt1, hroom1⟩, hok, ⟨hbp, hbx, h13, h12⟩, hj, hcs32, by lia, zx32 hrax1' hc32,
                hlc, ?_⟩
            letI : IndCtx RState := T.I
            rw [hmR, hrc0]; exact readRest_cons_some (by lia) hm1 hf
          · try dsimp only at hm
            refine SepProp.Satisfies.mono ?_ hm
            refine SepProp.entails_trans (Q := (memRegion (L.RC + BitVec.ofNat 64 (4 * x.a.p.recs.length))
                (rtj.toNat - L.RC.toNat - 4 * x.a.p.recs.length) ∗ IbList rtj (u32s fvs) ∗
                memRegion (rtj + BitVec.ofNat 64 (4 * (x.a.p.recs[cs.length].mI + 1)))
                  (round8 (4 * (x.a.p.recs[cs.length].mI + 1)) - 4 * (x.a.p.recs[cs.length].mI + 1))) ∗ ?F)
              (by xent) ?_
            refine SepProp.entails_trans (sepConj_mono_left (lp_fold hrc (by simp [u32s, hfl]) hrt'')) ?_
            simp only [LoopMem, XC]
            xent
          · show 2 ^ 34 * (x.a.p.recs.length - cs.length) + concl + 1 < 2 ^ 34 * (x.a.p.recs.length - cs.length) + 2 ^ 33 + 1
            have hc32' : s1.regs.rax.toBitVec.toNat < 2 ^ 32 := by rw [hrax1']; exact hc32
            lia
  case ht =>
    rename_i hz
    have hjn : cs.length = x.a.p.recs.length := by
      have := congrArg BitVec.toNat hz
      rw [hbp] at this; simp at this; lia
    simp only [LoopMem, Saved, XC]
    xrun hk
    xend
    have ht104 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 104#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hrun : mR T x.a x.fe x.σ = .ok (some ⟨L.sls, cs⟩, σj) := by
      letI : IndCtx RState := T.I
      rw [hmR, hjn, List.drop_length]; exact readRest_nil _ _ _ _
    have hmp := motPosOf_length_le L.sls
    have hn32 := hok.n32
    unfold readC
    rw [ibWC_outcome]
    refine ConLecheX86.F2.Prove.F11.ibC.out_ret T (some ⟨L.sls, cs⟩) σj xj φj rtj ?_ (by first | rfl | exact hb.df)
      ⟨rfl, rfl, rfl, rfl, hb.r14, hb.r15⟩ hb.kept
      ⟨hrun, rfl, hst.rep, hst.geo, hst.acc, hst.ext, hst.φle, hst.ext_pk, hst.rt, hst.room⟩ ?_
    · show s.regs.rsp.toBitVec + 112#64 = t.regs.rsp.toBitVec + 8#64
      rw [ht104]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · have e104 : t.regs.rsp.toBitVec - 104#64 = s.regs.rsp.toBitVec := by rw [ht104]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e96 : t.regs.rsp.toBitVec - 96#64 = s.regs.rsp.toBitVec + 8#64 := by rw [ht104]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e88 : t.regs.rsp.toBitVec - 88#64 = s.regs.rsp.toBitVec + 16#64 := by rw [ht104]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e80 : t.regs.rsp.toBitVec - 80#64 = s.regs.rsp.toBitVec + 24#64 := by rw [ht104]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e72 : t.regs.rsp.toBitVec - 72#64 = s.regs.rsp.toBitVec + 32#64 := by rw [ht104]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e64 : t.regs.rsp.toBitVec - 64#64 = s.regs.rsp.toBitVec + 40#64 := by rw [ht104]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e56 : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec + 48#64 := by rw [ht104]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e48 : t.regs.rsp.toBitVec - 48#64 = s.regs.rsp.toBitVec + 56#64 := by rw [ht104]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e40 : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec + 64#64 := by rw [ht104]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e32 : t.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec + 72#64 := by rw [ht104]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e24 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec + 80#64 := by rw [ht104]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e16 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 88#64 := by rw [ht104]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 96#64 := by rw [ht104]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [lp_sw, lp_sw] at hm
      have hro := lp_readOut x.a.out L.SA L.M L.RC x.rt rtj L.sls L.Ps cs hok.sa (by lia) (by lia) hcs32
        hok.ps hok.m hok.mw hn32
      rw [hjn] at hro
      rw [hjn, Nat.sub_self, memRegion_zero] at hm
      refine SepProp.Satisfies.mono ?_ hm
      refine SepProp.entails_trans (Q := (RdCells x.a.out L.sls.length (motPosOf L.sls).length L.SA L.RC ∗
          memRegion x.rt (L.SA.toNat - x.rt.toNat) ∗
          (slotArr L.SA L.sls L.Ps ∗ IbList L.M (u32s (motPosOf L.sls)) ∗
            memRegion (L.M + BitVec.ofNat 64 (4 * (motPosOf L.sls).length))
              (round8 (4 * L.sls.length) - 4 * (motPosOf L.sls).length) ∗
            chunks L.sls L.Ps (L.M + BitVec.ofNat 64 (round8 (4 * L.sls.length))) L.RC) ∗
          IbList L.RC (u32s cs) ∗ memRegion (L.RC + BitVec.ofNat 64 (4 * x.a.p.recs.length))
            (rtj.toNat - L.RC.toNat - 4 * x.a.p.recs.length)) ∗
          ((s.regs.rsp.toBitVec + 104#64) ↦₆₄ ra.toBitVec ∗ (s.regs.rsp.toBitVec + 96#64) ↦₆₄ t.regs.rbx.toBitVec ∗
            (s.regs.rsp.toBitVec + 88#64) ↦₆₄ t.regs.rbp.toBitVec ∗
            (s.regs.rsp.toBitVec + 80#64) ↦₆₄ t.regs.r12.toBitVec ∗
            (s.regs.rsp.toBitVec + 72#64) ↦₆₄ t.regs.r13.toBitVec ∗ memRegion (s.regs.rsp.toBitVec + 64#64) 8 ∗
            (s.regs.rsp.toBitVec + 56#64) ↦₆₄ BitVec.ofNat 64 L.sls.length ∗ (s.regs.rsp.toBitVec + 48#64) ↦₆₄ L.SA ∗
            (s.regs.rsp.toBitVec + 40#64) ↦₆₄ L.RC ∗
            (s.regs.rsp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 (motPosOf L.sls).length ∗
            (s.regs.rsp.toBitVec + 24#64) ↦₆₄ L.M ∗ (s.regs.rsp.toBitVec + 16#64) ↦₆₄ x.a.out ∗
            (s.regs.rsp.toBitVec + 8#64) ↦₆₄ x.a.pa ∗ s.regs.rsp.toBitVec ↦₆₄ x.rt ∗
            KCells T.V x.S x.B xj ∗ KnotWords x.S x.lim φj false ∗ IbRoom x.S x.rb rtj x.rl ∗
            (x.a.pa ↦₆₄ᵣ* x.a.hdr ∗ shMembers x.a.hdr ↦₆₄ᵣ* x.a.mws ∗ shRecs x.a.hdr ↦₆₄ᵣ* x.a.rs) ∗
            memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ R)) (by simp only [RdCells]; xent) ?_
      refine SepProp.entails_trans (sepConj_mono_left hro) ?_
      simp only [readSig]
      rw [frameDown13 (lo := x.lo) (r := t.regs.rsp.toBitVec) (by lia), e104, e96, e88, e80, e72, e64, e56, e48,
        e40, e32, e24, e16, e8, ht104]
      xent
end ConLecheX86.F2.Prove.F11.Dread.ReadProof
