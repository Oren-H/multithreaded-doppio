import ConLecheX86.F2.Prove.F11.DreadMinorH
import ConLecheX86.F2.Prove.F11.ClassOfMotiveVar
import ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Store (StoreImg2 StoreImgOK2 ArenaOK2 pack HotCells StoreCells2 FieldsOK2)
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s ihWords SlotFits)

namespace ConLecheX86.F2.Prove.F11.Dread.MinorP
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dread
open ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor (code)

variable (T : TierI) [XHost]

theorem const_lt {st : Store} (hwf : st.WF) {h n us : Nat} (hv : st.viewE? h = some (.const n us)) :
    n < h ∧ us < h := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  exact ⟨hwf.kids_lt hn n (by simp [Node.kids]), hwf.kids_lt hn us (by simp [Node.kids])⟩

theorem constNameP_some {st : Store} {h n us : Nat} (hv : st.viewE? h = some (.const n us)) :
    constNameP st h = some n := by
  unfold constNameP; rw [hv]

theorem constNameP_none {st : Store} {h : Nat} {e : NodeE} (hv : st.viewE? h = some e)
    (hn : ConLecheX86.Prove.Store.tagOf (.e e) ≠ 4) : constNameP st h = none := by
  unfold constNameP; rw [hv]
  cases e <;> first | rfl | exact absurd rfl hn

set_option maxHeartbeats 1600000 in
theorem r_hd2 {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 96 ≤ nd)
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) (a : IArgs T MinorArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) (g : G1 T) (c h : Nat) :
    (cuts T nd a R ra t).Region ((minorC T nd).Outcome 0 a R ra t) (.hd2 g c h) := by
  xenter hk
  obtain ⟨⟨htsp, hdf, hkept, e14, e15, hal, hA, hC⟩, hP, hcx, h13, hc32, hbp, hbx, hlh, p, last, hfs, hcv, hla,
    hhl', hfn⟩ := hpre
  obtain ⟨⟨h14, h15, -, -, -, -, hneed, -⟩, -⟩ := id hA
  obtain ⟨-, hra, -, harea⟩ := id hC
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hsN := sN htsp hneed' (by lia)
  have hok := hP.2.1.1
  have hka1 := hP.2.2.2.1
  have hroom1 : IbRoomOK a.rb g.rt1 a.rl := hP.2.2.2.2.2.2.2.2.1
  have hn32 : g.fvs.length < 2 ^ 32 := hP.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hlh
  obtain ⟨h0, h3, hwl, hhl, h32⟩ := live_facts hok hlh
  have htag := tag_val hok hv
  have hS : s.regs.r14.toBitVec = a.S := by rw [e14]; exact h14
  have hBs : s.regs.r15.toBitVec = a.B := by rw [e15]; exact h15
  have hBw : RdOK s.regs.r15.toBitVec (4 * g.x1.img.us.length) := by rw [hBs]; exact hka1.1.2.1
  obtain ⟨hfr, hfw⟩ := frame_acc htsp harea (by lia)
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 96) (by show a.lo.toNat + 96 ≤ t.regs.rsp.toBitVec.toNat; lia)
    rwa [show t.noMem.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 by
      show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = _; rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hlo8 : a.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hrt1 : g.rt1.toNat = a.rt.toNat + round8 (4 * g.fvs.length) := hP.2.2.2.2.2.2.2.1
  delta MemB Frm
  xrun hk
  ·
    rename_i h5
    rw [hcx, htag] at h5
    obtain ⟨f, x, rfl⟩ := tag5 h5
    obtain ⟨⟨hf, hf3⟩, ⟨hx, -⟩⟩ := WalkPureAux.kids hok.wf hv
    have hfh := WalkPureAux.lt3 hf3
    have hw := kids_app hok hv
    have hf32 := (live_facts hok hf).2.2.2.2
    have hx32 := (live_facts hok hx).2.2.2.2
    xcut (.hd2 g c f)
    · refine ⟨⟨htsp, hdf, hkept, e14, e15, hal, hA, hC⟩, hP, ?_, h13, hc32, hbp, hbx, hf, p, last, hfs, hcv,
        hla, by lia, ?_⟩
      · rw [hcx]; exact ConLecheX86.Prove.Store.unit_val hw.1 hf32
      · rw [← hfn, appFnP_app hv hfh]
    · delta MemB Frm; xnormt; xsep hm
    · show Rk T (.hd2 g c f) < Rk T (.hd2 g c h)
      simp only [Rk]; lia
  ·
    rename_i h5 h4
    rw [hcx, htag] at h5 h4
    have hfh : appFnP g.σ1.store last = h := by rw [← hfn, appFnP_not (not_app hv (tag_ne h5))]
    have hcn := constNameP_none hv (tag_ne h4)
    have hn : minorTailP g.σ1.store a.a.nP (posOf a.a.ms) a.a.d g.fvs g.concl = none := by
      unfold minorTailP; rw [hfs]; simp only []; rw [hcv]; simp only []; rw [hla]; simp only []; rw [hfh, hcn]
    xcut (.none g.σ1 g.x1 g.φ1 g.rt1)
    · exact ⟨⟨htsp, hdf, hkept, e14, e15, hal, hA, hC⟩, fin_none T hP hn⟩
    · exact Satisfies.mono (memB_N_le T hBs hrt1) hm
    · show Rk T (.none g.σ1 g.x1 g.φ1 g.rt1) < Rk T (.hd2 g c h)
      simp only [Rk]; lia
  ·
    rename_i h5 h4
    rw [hcx, htag] at h5 h4
    obtain ⟨n, us, rfl⟩ := tag4 h4
    have hfh : appFnP g.σ1.store last = h := by rw [← hfn, appFnP_not (not_app hv (tag_ne h5))]
    have hcn := constNameP_some hv
    obtain ⟨hnl, husl⟩ := const_lt hok.wf hv
    have hw := flds_const hok hv (by lia) (by lia)
    have hmt : minorTailP g.σ1.store a.a.nP (posOf a.a.ms) a.a.d g.fvs g.concl =
        some (.minor c n (g.fvs.filterMap (ihP g.σ1.store a.a.nP (posOf a.a.ms) a.a.d))) := by
      unfold minorTailP; rw [hfs]; simp only []; rw [hcv]; simp only []; rw [hla]; simp only []; rw [hfh, hcn]
    have hcnv : BitVec.setWidth 64 (g.x1.img.us.getD (s.regs.rcx.toBitVec.toNat + 2) 0#32)
        = BitVec.ofNat 64 n := by
      apply BitVec.eq_of_toNat_eq
      rw [hcx, ConLecheX86.Prove.Store.unit_val hw.1 (by lia), BitVec.toNat_ofNat]; lia
    rw [frame_split hlo8]
    refine wpS_callR' (by xtgt) hal0 (x := (⟨a.rb, g.rt1, a.rl⟩ : AllocArgs))
      (F := ?F2) (D := 8) (by decide) (by decide) ?hm2 ?hal2 ?hdf2 ?hargs2 ?hret2 ?hend2 ?hacc2 ?hstk2
    case hm2 =>
      dsimp only [ibAllocC, Reg64s.get64]
      rw [F7.callEntry_r14]; dsimp only; rw [hS]
      xent
    case hal2 => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf2 => exact hdf
    case hargs2 => exact hroom1
    case hacc2 =>
      show IbRoomAcc s.regs.r14.toBitVec g.rt1 a.rl
      rw [hS]; exact hra.mono (by lia) hroom1.le2
    case hstk2 =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
      exact StackArea.guard (slack := 0) harea' (by have := harea'.1; lia)
    case hend2 =>
      intro ra' a' s' hg hm'
      refine Runs.done (Or.inl (out_end_of T hg ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact e14
      · rw [F7.callEntry_r15]; exact e15
      · iterate 10 apply any_absorb
        exact hm'
    case hret2 =>
      intro s2 hres2
      obtain ⟨hrax2, -⟩ := hres2
      simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.set64, Reg64s.get64]
      simp only [sepConj_assoc, sepConj_pure_left_comm]
      refine wpS_pure fun ⟨hle, _⟩ => ?_
      have e8n : (s.regs.rbx.toBitVec * 8#64).toNat = 8 * g.fvs.length := by
        rw [BitVec.toNat_mul, hbx]; simp only [BitVec.toNat_ofNat]; lia
      have hr8 : round8 (8 * g.fvs.length) = 8 * g.fvs.length := by unfold round8; lia
      rw [e8n] at hle
      rw [e8n, hr8, hS]
      xrun hk
      xcut (.ih g c n g.fvs.length)
      · refine ⟨⟨htsp, rfl, hkept, e14, e15, hal, hA, hC⟩, hP, hmt, hc32, by lia, Nat.le_refl _, hle, hbx, ?_,
          hrax2, ?_, h13, rfl, rfl, rfl, fun f hf => by rw [Nat.sub_self, List.take_zero] at hf; cases hf⟩
        · show s.regs.rbp.toBitVec = _
          rw [hbp, Nat.sub_self, Nat.mul_zero]; exact (BitVec.add_zero _).symm
        · simp [doneL]
      · rw [hcnv] at hm
        delta MemC Frm; xnormt
        simp only [doneL, Nat.sub_self, List.take_zero, List.drop_zero, List.filterMap_nil, ihWords,
          List.length_nil, Nat.mul_zero, pointsToWords32_nil, emp_sepConj, BitVec.add_zero, Nat.sub_zero]
        rw [frame_split hlo8]
        xsep hm
      · show Rk T (.ih g c n g.fvs.length) < Rk T (.hd2 g c h)
        simp only [Rk]; lia

end ConLecheX86.F2.Prove.F11.Dread.MinorP
