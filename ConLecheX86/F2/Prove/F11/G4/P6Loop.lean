import ConLecheX86.F2.Prove.F11.G4.P6PB
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P6Model
import ConLecheX86.F2.Prove.F11.G4.P6Read
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenLemmas
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P6.Loop
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P6

open ConLecheX86.F2.Prove.F11.G4.P6.PB

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4.P6
open ConLecheX86.F2.Prove.F11.G4.P6.PrefixBinders (code)
open ConLecheX86.Prove.F11.G4T.MajorNfs (wpS_sat_ex wpS_sat_pure roomOK_alloc callEntry_r14' end_any')
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO RdCellsRO RdFits slotArrRO slotCellsRO SlotCellsRO SlotFits)
open ConLecheX86.Prove.F11.Dread (fvarTyP)

theorem addr24_succ' (A : BitVec 64) (j : Nat) :
    A + 24#64 + BitVec.ofNat 64 (24 * j) = A + BitVec.ofNat 64 (24 * (j + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 24 + BitVec.ofNat 64 (24 * j) = BitVec.ofNat 64 (24 * (j + 1))
  rw [BitVec.ofNat_add_ofNat]
  congr 1
  lia

theorem slotArr_split' [XHost] (A : BitVec 64) (sls : List ClassSlot) (Ps : List (BitVec 64)) (j : Nat)
    (hj : j < sls.length) (hP : Ps.length = sls.length) :
    slotArrRO A sls Ps =
      slotArrRO A (sls.take j) (Ps.take j) ∗ (slotCellsRO (A + BitVec.ofNat 64 (24 * j)) sls[j] (Ps.getD j 0#64) ∗
        slotArrRO (A + BitVec.ofNat 64 (24 * j) + 24#64) (sls.drop (j + 1)) (Ps.drop (j + 1))) := by
  induction j generalizing A sls Ps with
  | zero =>
    match sls, Ps, hP with
    | sl :: sls, P :: Ps, _ =>
      simp [slotArrRO]
  | succ j ih =>
    match sls, Ps, hP with
    | sl :: sls, P :: Ps, hP =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hP hj
      have := ih (A + 24#64) sls Ps (by lia) hP
      simp only [slotArrRO, List.take_succ_cons, List.drop_succ_cons, List.getElem_cons_succ,
        List.getD_cons_succ]
      rw [this, addr24_succ', sepConj_assoc]

variable [XHost] (T : TierI)

omit [XHost] in
/-- The answer's room past `L` cells: the rest of the answer's own room, then the callees' part. -/
theorem room_split (a : IArgs T PbA) (L : Nat) (rt' : BitVec 64) (hL : 4 * L ≤ round8 (4 * nN T a))
    (htop : (top1 T a).toNat = a.rt.toNat + round8 (4 * nN T a)) (hle : (top1 T a).toNat ≤ rt'.toNat) :
    memRegion (a.rt + BitVec.ofNat 64 (4 * L)) (rt'.toNat - (a.rt.toNat + 4 * L)) =
      memRegion (a.rt + BitVec.ofNat 64 (4 * L)) (round8 (4 * nN T a) - 4 * L) ∗
        memRegion (top1 T a) (rt'.toNat - (top1 T a).toNat) := by
  have hrt := rt'.isLt
  have hsz : rt'.toNat - (a.rt.toNat + 4 * L) = (round8 (4 * nN T a) - 4 * L) + (rt'.toNat - (top1 T a).toNat) := by
    lia
  rw [hsz, memRegion_split _ _ _ (by lia)]
  have hb : a.rt + BitVec.ofNat 64 (4 * L) + BitVec.ofNat 64 (round8 (4 * nN T a) - 4 * L) = top1 T a := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; lia
  rw [hb]

omit [XHost] in
theorem wt_step {n s : Nat} (h : s < n) : (n - s - 1) * Wt + Wt = (n - s) * Wt := by
  rw [← Nat.succ_mul]; congr 1; lia

/-- **Lend the CCTL of class `c` out of `G_CTORS`** (at the level of `wpS`): the pin and the CCTL as read-only copies,
`G_CTORS` staying whole. -/
theorem wpS_lend_ctors {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F : SepProp} {A : BitVec 64} {xss : List (List ClassCtor)} {c : Nat}
    (hx : c < xss.length) (he : ∀ m, SepProp.Satisfies P m → SepProp.Satisfies (CtorsRO A xss ∗ F) m)
    (h : ∀ as : List (BitVec 64), as.length = xss.length → RdOK A (8 * as.length) →
      wpS p Q E s (SepProp.Satisfies (CtorsRO A xss ∗ ((A ↦₆₄ᵣ* as) ∗
        (CctlRO (as.getD c 0#64) (xss.getD c []) ∗ F))))) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨as, h1, h2, h3⟩ := sat_ctors_lend hx (he m hm)
  exact h as h1 h2 m h3

omit [XHost] in
theorem ult_dec (x y : BitVec 64) : x.ult y = decide (x.toNat < y.toNat) := rfl

set_option maxHeartbeats 4000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (nd nm : Nat) (hnm : nm + 64 ≤ nd)
    (hmot : (ConLecheX86.F2.Prove.F11.G4.P2.motiveTyIC T nm).Meets 0 (Kraken.Labels.label! "ib_gen_motive_ty"))
    (a : IArgs T PbA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GL T) :
    (cuts T nd a R ra t).Region ((pbC T nd).Outcome 0 a R ra t) (.loop g) := by
  xenter hk
  obtain ⟨hC, hbp, h13, hsle, hlen, hlt, hliv, hsd, hrep', hgeo, hka', hext, hφ', hext_pk, htop', hroom'⟩ := hpre
  obtain ⟨hsp, hbx, h12, h14, h15, hdf, hkept, h14t, h15t, ⟨s0, hs0, hargs, hacc⟩, hal, hrl, hroom1, htop1, hpn⟩ :=
    id hC
  obtain ⟨h14a, h15a, ⟨hdi, hlive, hctl, hsz⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, hxa, harea⟩ := id hacc
  refine wpS_sat_pure (by
    conv =>
      lhs
      simp only [loopMem, frameMem, GRO, GROw, sepConj_assoc, sepConj_pure_left_comm]
    exact entails_refl _) (fun hG => ?_)
  obtain ⟨hgok, hGrd, hsl, hfits, hRDa, hSAa⟩ := hG
  have hGrd0 := hGrd
  rw [← hbx] at hGrd
  rw [words8 _ _ hgok.len, ← hbx]
  simp only [RdRO, RdCellsRO]
  have hr0 := s.regs.rsp.toBitVec.isLt
  have hneed' : a.lo.toNat + (48 + nd) ≤ s0.regs.rsp.toBitVec.toNat := hneed
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by lia)
  have ht40 : s0.regs.rsp.toBitVec - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec := by
    rw [hs0, hsp]; exact BitVec.add_sub_cancel _ _
  rw [ht40] at hsr hsw
  have r8 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := hsr.sub 8 8 (by lia)
  have r16 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := hsr.sub 16 8 (by lia)
  have r24 : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := hsr.sub 24 8 (by lia)
  have r32 : RdOK (s.regs.rsp.toBitVec + 32#64) 8 := hsr.sub 32 8 (by lia)
  have r40 : RdOK (s.regs.rsp.toBitVec + 40#64) 8 := hsr.sub 40 8 (by lia)
  have hns : a.a.g.slots.length < 2 ^ 32 := hsl ▸ hfits.2.1
  have hsr40 : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have e : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 := by rw [hsp]; exact (BitVec.add_sub_cancel _ _).symm
    have ht48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by rw [← hs0]; lia
    rw [e, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia
  by_cases hdone : g.s = a.a.g.slots.length
  ·
    xrunH hk
    ·
      have hne : (s.regs.rbp.toBitVec == BitVec.setWidth 64 (BitVec.ofNat 32 a.a.q.rd.slots.length)) = false := by
        assumption
      have hne' := beq_eq_false_iff_ne.1 hne
      exact absurd (BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hbp, hsl]; lia)) hne'
    · xend
      have hd' : @SDone RState T.I a.a.g a.σ a.a.g.slots.length g.σ g.acc := hdone ▸ hsd
      have hpl := pbs_live T a hrep hlive
      have hpb := pbs_lt T a hrep hlive
      have hpn' := pbs_length T a hpn
      have hL : (pbs T a ++ g.acc).length = a.a.g.nP + a.a.g.slots.length := by
        rw [List.length_append, hpn', hlen, hdone]
      have hr8 : 4 * (a.a.g.nP + a.a.g.slots.length) ≤ round8 (4 * nN T a) := by
        unfold round8; simp only [nN]; lia
      refine ConLecheX86.F2.Prove.F11.ibC.out_ret T (some (pbs T a ++ g.acc)) g.σ g.x g.φ g.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
        ⟨pb_model_some T a hlive hd', ⟨rfl, fun h hh => ?_⟩, hrep', hgeo, hka', hext, hφ', hext_pk, by lia, hroom'⟩ ?_
      · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · rcases List.mem_append.1 hh with h1 | h1
        · exact (hpl h h1).ext hext
        · exact hliv h h1
      · have hlo40 : a.lo.toNat + 40 ≤ (s.regs.rsp.toBitVec + 40#64).toNat := by
          rw [← hsp, ← hs0]; lia
        simp only [pbSig, pbOut, MachineData.noMem]
        rw [h12, pure_sepConj_of_true (show a.rt = a.rt ∧ a.rt.toNat + 4 * (pbs T a ++ g.acc).length ≤ g.rt.toNat ∧
          ∀ h ∈ pbs T a ++ g.acc, h < 2 ^ 32 from ⟨rfl, by rw [hL]; lia, fun h hh => by
            rcases List.mem_append.1 hh with h1 | h1
            · exact hpb h h1
            · exact hlt h h1⟩), hL, room_split T a _ g.rt hr8 htop1 htop']
        rw [hdone] at hm
        simp only [GRO, GROw, RdRO, RdCellsRO]
        rw [pure_sepConj_of_true ⟨hgok, hGrd0, hsl, hfits, hRDa, hSAa⟩, words8 _ _ hgok.len, ← hbx]
        rw [hsp, frame5s hlo40]
        xsep hm
  ·
    have hs : g.s < a.a.g.slots.length := by lia
    have hsr' : g.s < a.a.q.rd.slots.length := by rw [hsl]; exact hs
    have h24 : BitVec.ofNat 64 (24 * g.s) = s.regs.rbp.toBitVec * 24#64 := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, BitVec.toNat_mul, hbp]; lia
    have hSA1 : RdOK (a.a.q.SA + s.regs.rbp.toBitVec * 24#64) 24 := by
      rw [← h24]; exact hSAa.sub _ _ (by lia)
    rw [slotArr_split' _ a.a.q.rd.slots a.a.q.Ps g.s hsr' hfits.1, h24]
    have hslot : a.a.q.rd.slots[g.s] = a.a.g.slots[g.s] := by simp only [hsl]
    have hfit := hfits.2.2 _ (List.getElem_mem hsr')
    rw [hslot] at hfit ⊢
    generalize hx : a.a.g.slots[g.s] = x at hfit ⊢
    cases x with
    | motive kk =>
      simp only [slotCellsRO, SlotCellsRO]
      xrunH hk
      ·
        have hnp0 : (BitVec.setWidth 32 (a.a.q.gw.getD 0 0#64)).toNat = a.a.g.nP := hgok.np
        have hcm : s.regs.r13.toBitVec.toNat = ((a.a.g.slots.take g.s).filter isMot).length := h13
        have hnp32 : a.a.g.nP < 2 ^ 32 := hnp0 ▸ (BitVec.setWidth 32 (a.a.q.gw.getD 0 0#64)).isLt
        have hstk : a.lo.toNat + nm + 64 + 8 ≤ s.regs.rsp.toBitVec.toNat := by
          rw [hs0] at hneed'; lia
        have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
          have := harea.below (n := 48) (by lia)
          rwa [show s0.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by
            rw [hs0, hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
        xcallI hmot with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
            ⟨a.a.G, a.a.g, a.a.q, ((a.a.g.slots.take g.s).filter isMot).length, a.a.g.nP + g.s⟩⟩ :
            IArgs T P2.MotA) (frame := F1)
        case hmem =>
          delta IAt P2.motSig
          dsimp only
          simp only [GRO, GROw, RdRO, RdCellsRO]
          rw [pure_sepConj_of_true ⟨hgok, hGrd0, hsl, hfits, hRDa, hSAa⟩, words8 _ _ hgok.len, ← hbx,
            slotArr_split' _ a.a.q.rd.slots a.a.q.Ps g.s hsr' hfits.1, h24, hslot, hx]
          simp only [slotCellsRO, SlotCellsRO]
          xent
        case h14 => rw [h14]; exact h14t
        case h15 => rw [h15]; exact h15t
        case hregs =>
          refine ⟨hbx, hcm, ?_, P2.GLive.ext hext hlive⟩
          show (s.regs.rbp.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 0 0#64))).toNat =
            a.a.g.nP + g.s
          rw [BitVec.toNat_add, BitVec.toNat_setWidth, hnp0, hbp]
          lia
        case hrep => exact hrep'
        case htop => exact Nat.le_trans hφ' hφ
        case hlo => exact hlim
        case hneed => show a.lo.toNat + (nm + 64) + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
        case hroom => exact hroom'
        case hacc => exact hka'
        case hracc => exact hra.mono (rt' := g.rt) (by lia) hroom'.le2
        case hxacc => trivial
        case harea => exact harea'
        case hal =>
          show s.regs.rsp.toBitVec.toNat % 16 = 0
          lia
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
          · rw [F7.callEntry_r14, h14]
          · rw [F7.callEntry_r15, h15]
          · exact end_any' hm' (by xent)
        case hret =>
          intro s1 v σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroomc
          delta IAt P2.motSig
          dsimp only at hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroomc ⊢
          xrunH hk
          have hcnt : ((a.a.g.slots.take (g.s + 1)).filter isMot).length =
              ((a.a.g.slots.take g.s).filter isMot).length + 1 := by
            rw [motCount_succ _ _ hs, hx]; rfl
          have hcl : ((a.a.g.slots.take g.s).filter isMot).length ≤ g.s := by
            refine Nat.le_trans (List.length_filter_le _ _) ?_
            rw [List.length_take]; lia
          xcut (.ty ⟨⟨g.s, σ1, x1, φ1, rt1, g.acc⟩, g.σ, v⟩)
          · refine ⟨⟨hsp, hbx, h12, h14, h15, by first | rfl | exact hdf, hkept, h14t, h15t, ⟨s0, hs0, hargs, hacc⟩,
              hal, hrl, hroom1, htop1, hpn⟩, hbp, ?_, hs, hlen, hlt, fun h hh => (hliv h hh).ext hext1, hsd,
              ⟨.motive kk, by rw [List.getElem?_eq_getElem hs, hx], by rw [@slotTy_motive RState T.I]; exact hM1⟩, hres1, hrep1,
              ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1, hka1, ConLecheX86.Model.Store.Ext.trans hext hext1, Nat.le_trans hφ1 hφ', (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), Nat.le_trans htop' hrt1,
              hroomc⟩
            show (s.regs.r13.toBitVec + 1#64).toNat = ((a.a.g.slots.take (g.s + 1)).filter isMot).length
            rw [BitVec.toNat_add, h13, hcnt]; simp only [BitVec.toNat_ofNat]; lia
          · simp only [loopMem, frameMem]
            rw [← junk_join htop' hrt1]
            xsep hm
          · show (a.a.g.slots.length - g.s - 1) * Wt + 1 < (a.a.g.slots.length - g.s) * Wt
            have hW : 1 < Wt := Nat.one_lt_two_pow (by decide)
            rw [← wt_step hs]; lia
      ·
        have he : s.regs.rbp.toBitVec = BitVec.setWidth 64 (BitVec.ofNat 32 a.a.q.rd.slots.length) := by
          assumption
        have := congrArg BitVec.toNat he
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hbp, hsl] at this
        lia
    | minor c C ihs =>
      simp only [slotCellsRO, SlotCellsRO]
      have hc32 : c < 2 ^ 32 := hfit.1
      have hC32 : C < 2 ^ 32 := hfit.2.1
      have hcN : (BitVec.setWidth 64 (BitVec.ofNat 32 c)).toNat = c := by
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
      have hncl : (BitVec.setWidth 32 (a.a.q.gw.getD 0 0#64 >>> 32)).toNat = a.a.g.ctors.length := by
        rw [hgok.nctors]; exact hgok.ncls
      have hnp0 : (BitVec.setWidth 32 (a.a.q.gw.getD 0 0#64)).toNat = a.a.g.nP := hgok.np
      have hnp32 : a.a.g.nP < 2 ^ 32 := hnp0 ▸ (BitVec.setWidth 32 (a.a.q.gw.getD 0 0#64)).isLt
      have hW : 1 < Wt := Nat.one_lt_two_pow (by decide)
      xrunH hk
      ·
        have he : s.regs.rbp.toBitVec = BitVec.setWidth 64 (BitVec.ofNat 32 a.a.q.rd.slots.length) := by
          assumption
        have := congrArg BitVec.toNat he
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hbp, hsl] at this
        lia
      ·
        have hge : (BitVec.setWidth 64 (BitVec.ofNat 32 c)).ult
            (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 0 0#64 >>> 32))) = false := by assumption
        rw [ult_dec, decide_eq_false_iff_not, hcN, BitVec.toNat_setWidth, hncl] at hge
        have hcge : a.a.g.ctors.length ≤ c := by lia
        have hnil : a.a.g.ctors.getD c [] = [] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hcge]; rfl
        have ht : (@slotTy RState T.I a.a.g g.s a.a.g.slots[g.s]).run g.σ = .ok (Option.none, g.σ) := by
          rw [hx, @slotTy_minor RState T.I, hnil, List.find?_nil]; rfl
        xcut (.none g)
        · exact ⟨hC, hsle, hlen, pb_model_none T a hlive hs hsd ht, hrep', hgeo, hka', hext, hφ', hext_pk, htop', hroom'⟩
        · simp only [loopMem, frameMem, GRO, GROw, RdRO, RdCellsRO]
          rw [pure_sepConj_of_true ⟨hgok, hGrd0, hsl, hfits, hRDa, hSAa⟩, words8 _ _ hgok.len, ← hbx,
            slotArr_split' _ a.a.q.rd.slots a.a.q.Ps g.s hsr' hfits.1, h24, hslot, hx]
          simp only [slotCellsRO, SlotCellsRO]
          xsep hm
        · show 0 < (a.a.g.slots.length - g.s) * Wt
          exact Nat.mul_pos (by lia) (by lia)
      ·
        have hlt' : (BitVec.setWidth 64 (BitVec.ofNat 32 c)).ult
            (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 0 0#64 >>> 32))) = true := by assumption
        rw [ult_dec, decide_eq_true_eq, hcN, BitVec.toNat_setWidth, hncl] at hlt'
        have hcl : c < a.a.g.ctors.length := by lia
        refine wpS_lend_ctors (F := ?F) hcl (fun m hm => by xsep hm) (fun as hasl hasr => ?_)
        refine wpS_sat_pure (by
          conv =>
            lhs
            simp only [CctlRO, sepConj_assoc, sepConj_pure_left_comm]
          exact entails_refl _) (fun hP => ?_)
        have hac : as.getD c 0#64 = as.getD (BitVec.setWidth 64 (BitVec.ofNat 32 c)).toNat 0#64 := by rw [hcN]
        have hcb : (BitVec.setWidth 64 (BitVec.ofNat 32 c)).toNat < as.length := by rw [hcN, hasl]; exact hcl
        rw [hac]
        xrunH hk
        have hRc := hP.1
        rw [hac] at hRc
        generalize hAc : as.getD (BitVec.setWidth 64 (BitVec.ofNat 32 c)).toNat 0#64 = Ac at hRc ⊢
        xrunH hk
        xcut (.find ⟨g, as, c, C, 0⟩)
        · refine ⟨⟨hC, hbp, h13, hsle, hlen, hlt, hliv, hsd, hrep', hgeo, hka', hext, hφ', hext_pk, htop', hroom'⟩, hs,
            ⟨ihs, by rw [List.getElem?_eq_getElem hs, hx]⟩, hcl, hC32, hcN, ?_, ?_, hasl, hasr, ?_, ?_, rfl,
            Nat.zero_le _, fun i _ hi => absurd hi (Nat.not_lt_zero _)⟩
          · show (BitVec.setWidth 64 (BitVec.ofNat 32 C)).toNat = C
            rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hC32]
            exact Nat.mod_eq_of_lt (Nat.lt_trans hC32 (by decide))
          · show (s.regs.rbp.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 0 0#64))).toNat =
              a.a.g.nP + g.s
            rw [BitVec.toNat_add, BitVec.toNat_setWidth, hnp0, hbp]
            lia
          · show (BitVec.ofNat 64 (a.a.g.ctors.getD c []).length).toNat = _
            rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hP.2
          · show Ac + 8#64 = cctAt as c 0
            rw [cctAt, hac, hAc]; simp
        · simp only [findMem, CctlRO, loopMem, frameMem, GRO, GROw, RdRO, RdCellsRO]
          rw [pure_sepConj_of_true hP, pure_sepConj_of_true ⟨hgok, hGrd0, hsl, hfits, hRDa, hSAa⟩, hac, hAc,
            words8 _ _ hgok.len, ← hbx, slotArr_split' _ a.a.q.rd.slots a.a.q.Ps g.s hsr' hfits.1, h24, hslot, hx]
          simp only [slotCellsRO, SlotCellsRO]
          xsep hm
        · show (a.a.g.slots.length - g.s - 1) * Wt + 3 + ((a.a.g.ctors.getD c []).length - 0) <
            (a.a.g.slots.length - g.s) * Wt
          have h64 : 2 ^ 64 + 4 ≤ Wt := by decide
          have := hP.2
          rw [← wt_step hs]; lia
end ConLecheX86.F2.Prove.F11.G4.P6.Loop