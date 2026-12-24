import ConLecheX86.F2.Prove.F11.Tbl.SpbLemmas
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Code
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Tbl
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Tbl
open ConLecheX86.Prove.F11.Leaf (u32s LiveNm)

namespace ConLecheX86.F2.Prove.F11.Tbl.Spb
open_if_ns ConLecheX86.Prove

variable [XHost] (T : TierI)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Tbl.StructProjBodiesCode.code k) (nd : Nat)
    (hstrip : (stripPisBodyKW T nd).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
    (halloc : (allocIC T nd).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T SpbA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 T nd a R ra t).Region ((spbKC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hcx, h8, hT, hcty, hnP, hnF, hdal, hdend⟩, hrep, hφ, hlim, hneed, hroom⟩, -⟩ :=
    id hargs
  obtain ⟨hka, hra, hwd, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (64 + nd) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h56 : a.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) h56
  have hr56 : (s.regs.rsp.toBitVec - 56#64).toNat = s.regs.rsp.toBitVec.toNat - 56 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 56#64 - 8#64) := by
    have := harea.below (n := 64) (by lia)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 56#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hal' : (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0 := by lia
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  rw [frame7 h56]
  refine wpS_open32 (a := a.a.dst) (n := a.a.nF) (by lia) (by xent) fun cd hcd => ?_
  xrun hk
  refine wpS_callKW T (F := ?F1) (by xtgt) hstrip
    (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.lo, a.lim, a.rb, a.rt, a.rl, ⟨a.a.nP, a.a.cty⟩⟩ : IArgs T NE)
    ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hw => trivial
  case hmem =>
    simp only [IAt, stripPisBodySig, sepConj_emp]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs =>
    refine ⟨hsi, ?_, hcty⟩
    show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat = _
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
    exact hcx
  case hrep => exact hrep
  case htop => exact hφ
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat; lia
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal'
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKWC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14'
    · rw [F7.callEntry_r15]; exact h15'
    · xdropL hm'
  case hret =>
    intro s1 v1 σ1 x1 φ1 rt1 hm1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 henv1
    obtain ⟨r1, hs1, hr1⟩ := strip_inv T.I hm1
    have hwf1 : σ1.store.WF := hrep1.1.wf
    simp only [IAt, stripPisBodySig]
    xrun hk
    case ht =>
      have hz : s1.regs.rax.toBitVec = 0#64 := by assumption
      have hr1n : r1 = none := by
        cases r1 with
        | none => rfl
        | some p =>
          exfalso
          subst hr1
          have hres1' : s1.regs.rax.toBitVec.toNat = p.2 ∧ LiveE σ1.store p.2 := hres1
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hres1'.2
          have h1 := WalkPureAux.one_le hwf1 hw
          have h0 : s1.regs.rax.toBitVec.toNat = 0 := by rw [hz]; rfl
          have hp0 : p.2 = 0 := hres1'.1.symm.trans h0
          rw [hp0] at h1
          exact Nat.not_succ_le_zero 0 h1
      subst hr1n
      have hM := strip_none T.I (T := a.a.T) (nF := a.a.nF) hs1
      xend
      refine ConLecheX86.F2.Prove.F11.ibKWC.out_ret T none σ1 x1 φ1 rt1 ?_ (by first | rfl | exact hdf) ⟨hbx, hbp, h12, h13, h14', h15'⟩
        hkept ⟨hM, ⟨rfl, fun _ h => by cases h⟩, hrep1, hgeo1, hka1, hext1, hφ1, hext1_pk, hrt1, hroom1⟩ henv1 ?_
      · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
        rw [hsp]
      rw [← hsp, frame7 h56]
      have hm' := sat_weak (A := X86WP.Heap.pointsToWords32 a.a.dst cd) (B := memRegion a.a.dst (4 * a.a.nF)) hm
        (by xent) (by rw [← hcd]; exact words32_region _ _ (by lia))
      simp only [spbSig, spbOut, emp_sepConj]
      xsep hm'
    have hnz : (s1.regs.rax.toBitVec == 0#64) = false := by assumption
    obtain ⟨p, rfl⟩ : ∃ p, r1 = some p := by
      cases r1 with
      | some p => exact ⟨p, rfl⟩
      | none =>
        exfalso
        subst hr1
        have hr : s1.regs.rax.toBitVec.toNat = 0 := hres1
        have : s1.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq hr
        simp [this] at hnz
    subst hr1
    have hres1' : s1.regs.rax.toBitVec.toNat = p.2 ∧ LiveE σ1.store p.2 := hres1
    have hp32 : p.2 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hres1'.2
    have hnn : (s.regs.rdx.toBitVec + s.regs.rsi.toBitVec).toNat = a.a.nF + a.a.nP := by
      rw [BitVec.toNat_add, hdx, hsi]; exact Nat.mod_eq_of_lt (by lia)
    have hn4 : ((s.regs.rdx.toBitVec + s.regs.rsi.toBitVec) <<< 2).toNat = 4 * (a.a.nP + a.a.nF) := by
      rw [BitVec.toNat_shiftLeft, hnn, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by lia)]; lia
    refine F2.Prove.F11.wpS_callIE _ (F := ?F2) (by xtgt) halloc
      (⟨a.S, a.B, a.fe, x1, σ1, φ1, a.lo, a.lim, a.rb, rt1, a.rl, ⟨4 * (a.a.nP + a.a.nF)⟩⟩ : IArgs T AlA)
      ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc
      ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case hxargs => trivial
    case hmem =>
      simp only [IAt]
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs => exact hn4
    case hrep => exact hrep1
    case htop => exact Nat.le_trans hφ1 hφ
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat; lia
    case hroom => exact hroom1
    case hacc => exact hka1
    case hracc => exact IbRoomAcc.mono hra hrt1 hroom1.le2
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKWC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14'
      · rw [F7.callEntry_r15]; exact h15'
      · xdropL hm'
    case hret =>
      intro s2 v2 σ2 x2 φ2 rt2 hm2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2 hkeep
      have hσ2 : σ2 = σ1 := (pure_run hm2).2.symm
      subst σ2
      simp only [IAt]
      refine wpS_pure (by xent) fun hφ' => ?_
      obtain ⟨hrax2, hrt2e⟩ := hφ'
      have hr8 : 4 * (a.a.nP + a.a.nF) ≤ round8 (4 * (a.a.nP + a.a.nF)) := by unfold round8; lia
      have hr8' : round8 (4 * (a.a.nP + a.a.nF)) ≤ 2 ^ 64 := by have := rt2.isLt; lia
      have hsiv : s.regs.rsi.toBitVec = BitVec.ofNat 64 a.a.nP :=
        BitVec.eq_of_toNat_eq (by rw [hsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)])
      have hdxv : s.regs.rdx.toBitVec = BitVec.ofNat 64 a.a.nF :=
        BitVec.eq_of_toNat_eq (by rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)])
      have hpad : rt2.toNat - rt1.toNat - 4 * (a.a.nP + a.a.nF) =
          round8 (4 * (a.a.nP + a.a.nF)) - 4 * (a.a.nP + a.a.nF) := by lia
      refine wpS_open32p (a := rt1) (n := a.a.nP + a.a.nF) hr8 hr8' (by xent) fun cvF2 hcv => ?_
      xrun hk
      xcut (.ps ⟨0, σ1, x2, φ2, rt1, rt2, p.2, [], [], cvF2, cd⟩)
      · refine ⟨⟨?_, ?_, ?_, h8, ?_, h14', h15', rfl, hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal,
          hrep2, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1 hgeo2, hka2, hext1, Nat.le_trans hφ2 hφ1,
          ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk, hrt1, hrt2e.symm, hroom2,
          by simp [hcv], by simp [hcd], hres1'.2, by simp, by simp, hkeep.trans henv1⟩, Nat.zero_le _, rfl, rfl, DonePs.start T.I hs1⟩
        · rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
        · exact (zext32_toNat _).trans hdi
        · exact hrax2
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = p.2
          rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hres1'.1, Nat.mod_eq_of_lt hp32,
            Nat.mod_eq_of_lt (Nat.lt_trans hp32 (by decide))]
        · rw [← h14']; exact h14
        · rw [← h15']; exact h15
      · simp only [LMem, Leaf.u32s, List.map_nil, List.nil_append]
        rw [← hbx, ← hbp, ← h12, ← h13, ← hsiv, ← hdxv, hpad]
        obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := frame_offs s.regs.rsp.toBitVec
        rw [o1, o2, o3, o4, o5, o6, o7]
        xsep hm
      · lia

end ConLecheX86.F2.Prove.F11.Tbl.Spb
