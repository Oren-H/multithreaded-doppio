import ConLecheX86.F2.Prove.F7.Lazy
import ConLecheX86.Hand.Prove.F7.LazyInCode
import ConLecheX86.F2.Prove.F7.StepHead2Base
import ConLecheX86.F2.Prove.F7.StepHeadBWalk
import ConLecheX86.F2.Prove.F7.StepHeadBDone
import ConLecheX86.F2.Prove.F7.StepHeadBFind
import ConLecheX86.F2.Prove.F7.StepUnf2
import ConLecheX86.F2.Prove.F7.StepDisp2
import ConLecheX86.Hand.Prove.F7.LazyArms441

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Lazy
open_if_ns ConLecheX86.Prove
open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm
open ConLecheX86.F2.Prove.F7.Loop
open ConLecheX86.F2.Prove.F7.Step hiding contS b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b16c b16n b17 b18 b19 b20 code Callees Cut cuts CutMem FrameS r_hbS r_hb r_hbDone r_disp r_unfA r_unfB r_same r_quick r_out

section RegionsV

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) (UW : ConLecheX86.F2.Prove.F7.Loop.UnfoldM)

theorem s_sameU {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees V K UW nu n) (hfv : ViewFindStable V) (xL : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs V HHD) (g : G V) (w u : BitVec 64) (sl : List (BitVec 64))
    (σc : RState) (xc : KImg V) (φc : Nat) :
    (cuts V K UW n xL R ra t).Region ((lazyLC V K UW n).Outcome 0 xL R ra t)
      (.s y g w u (.sameU sl σc xc φc)) := by
  xenter hk
  obtain ⟨hctx, h13, hslh, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hM, ⟨hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hua, hub⟩ := hpre
  have hsl : cStackSlack = 331776 := rfl
  have ht104 : 104 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hla' := hla.ext hext
  have hlb' := hlb.ext hext
  have harea' : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 112) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
  simp only [CutMemL, FrameL] at hmem ⊢
  rw [← hsp] at hmem ⊢
  xrun hk
  refine wpS_callKJ _ (F := ?F1) (by xtgt) hc.stepc.uwl
    (⟨y.S, y.B, y.fe, xc, σc, φc, y.e, y.lo, y.lim, ⟨y.a.a, y.a.d, none⟩⟩ : KArgs V HDL)
    ?hmem ?h14 ?h15 ?hregs ?hxf ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt]; xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs =>
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hbx, h12, (by first | rfl | decide), hla'⟩
  case hxf => exact hua
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφn
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlo
  case hneed => show y.lo.toNat + nu + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (lazyLC.out_end_of V K UW hg' h14 h15 hkept (by first | exact any_absorb hm' | exact any_absorb (any_absorb hm'))))
  case hret =>
  intro s1 o1 σ1 x1 φ1 hu1 hres1 hrep1 hgeo1 hext1 hφ1 hc1 hext1_pk
  simp only [ConLecheX86.F2.Prove.F7.KAt]
  xrun hk
  ·
    have ho := uw_zero hrep1.1 hres1 (by assumption)
    subst ho
    xcut (.s y g w u (.out sl σ1 x1 φ1 .unknown)) <;> try (show (_ : Nat) < _; simp only [sMeas]; lia)
    · exact ⟨hctx, h13, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB, hal, hlo1, harea, hlo, hφn, hφt,
        hla, hlb⟩, hlen, hM.trans (both_none hu1), ⟨hbx, hbp, hslh⟩, hrep1, hgeo.trans hgeo1, hext.trans hext1,
        Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hacc.of_geom hgeo1⟩
    · simp only [CutMemL, FrameL]; rw [← hsp]; xsep hm

  ·
    obtain ⟨a₃, j₁, rfl, hr3, hl3⟩ := uw_ne hres1 (by assumption)
    refine wpS_callKJ _ (F := ?F2) (by xtgt) hc.stepc.uwl
      (⟨y.S, y.B, y.fe, x1, σ1, φ1, y.e, y.lo, y.lim, ⟨y.a.b, y.a.d, none⟩⟩ : KArgs V HDL)
      ?hmem ?h14 ?h15 ?hregs ?hxf ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt]; xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hbp, h12, (by first | rfl | decide), hlb'.ext hext1⟩
    case hxf => exact ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.unfoldable_ext hext1 (hfv hrep.2.2.1 hrep1.2.2.1) hub
    case hrep => exact hrep1
    case hn => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφn)
    case htop => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
    case hlo => exact hlo
    case hneed => show y.lo.toNat + nu + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact hacc.of_geom hgeo1
    case hxacc => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => rfl
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (lazyLC.out_end_of V K UW hg' h14 h15 hkept (by first | exact any_absorb hm' | exact any_absorb (any_absorb hm'))))
    case hret =>
    intro s2 o2 σ2 x2 φ2 hu2 hres2 hrep2 hgeo2 hext2 hφ2 hc2 hext2_pk
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    xrun hk
    ·
      have ho := uw_zero hrep2.1 hres2 (by assumption)
      subst ho
      xcut (.s y g w s1.regs.rax.toBitVec (.out sl σ2 x2 φ2 .unknown)) <;> try (show (_ : Nat) < _; simp only [sMeas]; lia)
      · exact ⟨hctx, h13, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB, hal, hlo1, harea, hlo, hφn, hφt,
          hla, hlb⟩, hlen, hM.trans (both_some_none hu1 hu2), ⟨hbx, hbp, hslh⟩, hrep2, hgeo.trans (hgeo1.trans hgeo2),
          hext.trans (hext1.trans hext2), Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ), (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext (hext1.trans hext2) hext_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)), hacc.of_geom (hgeo1.trans hgeo2)⟩
      · simp only [CutMemL, FrameL]; rw [← hsp]; xsep hm
    ·
      obtain ⟨b₃, j₂, rfl, hr4, hl4⟩ := uw_ne hres2 (by assumption)
      xcut (.s y g w s1.regs.rax.toBitVec (.quick ((sl.set 0 0#64).set 1 0#64) σ2 x2 φ2 a₃ b₃ 0)) <;> try (show (_ : Nat) < _; simp only [sMeas]; lia)
      · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB, hal, hlo1, harea, hlo, hφn, hφt,
          hla, hlb⟩, (by first | exact hlen | (rw [List.length_set, List.length_set]; exact hlen) | simpa using hlen), hr3, hr4, hl3.ext hext2, hl4,
          hM.trans (both_some_some hu1 hu2), hrep2,
          hgeo.trans (hgeo1.trans hgeo2), hext.trans (hext1.trans hext2), Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ), (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext (hext1.trans hext2) hext_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)),
          hacc.of_geom (hgeo1.trans hgeo2)⟩,
          (by rw [X86WP.Heap.getD_set_ne (sl.set 0 0#64) (i := 1) (j := 0) 0#64 0#64 (by decide)]
              exact headZ_cleared (by lia)),
          headZ_cleared (by rw [List.length_set]; lia), (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ))⟩
      · simp only [CutMemL, FrameL]; rw [← hsp]; xsep hm

set_option maxHeartbeats 4000000 in
theorem s_quick {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees V K UW nu n) (xL : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs V HHD) (g : G V) (w u : BitVec 64) (sl : List (BitVec 64)) (σc : RState) (xc : KImg V)
    (φc p q j : Nat) :
    (cuts V K UW n xL R ra t).Region ((lazyLC V K UW n).Outcome 0 xL R ra t)
      (.s y g w u (.quick sl σc xc φc p q j)) := by
  xenter hk
  obtain ⟨hctx, h13, ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx,
    hbp, hlp, hlq, hM, hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hz0, hz8, hcost⟩ := hpre
  have hφg : φc ≤ g.φ := by obtain ⟨rfl, -⟩ := id hctx; exact hφ
  have hsl : cStackSlack = 331776 := rfl
  have ht104 : 104 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hwf := hrep.1.wf
  have hp32 := hlp.lt32 hwf
  have hq32 := hlq.lt32 hwf
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  obtain ⟨vp, hvp⟩ := Option.isSome_iff_exists.mp hlp
  obtain ⟨vq, hvq⟩ := Option.isSome_iff_exists.mp hlq
  have hspp := span_of_viewE hrep.1 hvp
  have hspq := span_of_viewE hrep.1 hvq
  obtain ⟨⟨-, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hwB' : RdOK s.regs.r15.toBitVec (4 * xc.img.us.length) := by rw [h15s]; exact hwB
  have hiPL : s.regs.rbx.toBitVec.toNat < xc.img.us.length := by rw [hbx]; lia
  have hiQL : s.regs.rbp.toBitVec.toNat < xc.img.us.length := by rw [hbp]; lia
  simp only [CutMemL, FrameL, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s] at hmem ⊢
  xrun hk
  all_goals first
  |
    have hAp : BitVec.setWidth 8 (xc.img.us.getD s.regs.rbx.toBitVec.toNat 0#32) = 5#8 := by assumption
    have hAq : BitVec.setWidth 8 (xc.img.us.getD s.regs.rbp.toBitVec.toNat 0#32) = 5#8 := by assumption
    have hne : p ≠ q := by
      first
      | (have h : (BitVec.setWidth 32 s.regs.rbx.toBitVec == BitVec.setWidth 32 s.regs.rbp.toBitVec) = false := by
            assumption
         intro he; rw [beq_eq_false_iff_ne] at h; exact h ((lo32_eq_iff hbx hbp hp32 hq32).mpr he))
      | (have h : (BitVec.setWidth 32 s.regs.rbp.toBitVec == BitVec.setWidth 32 s.regs.rbx.toBitVec) = false := by
            assumption
         intro he; rw [beq_eq_false_iff_ne] at h; exact h ((lo32_eq_iff hbp hbx hq32 hp32).mpr he.symm))
    rw [hbx] at hAp
    rw [hbp] at hAq
    have hq0 := qd_app_app (k := K y.fe n y.e) (d := y.a.d) hne (isApp_of_tag8 hrep.1.arena hlp hAp)
      (isApp_of_tag8 hrep.1.arena hlq hAq)
    have hdq := lq_run (j := j) hq0
    xcut (.iter ⟨p, q, σc, xc, φc, g.m - j, sl.getD 0 0#64, sl.getD 1 0#64⟩)
    · exact iter_of_cont V K UW hctx h13
        ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩
        (hM.trans hdq) hcost ⟨hrep, hgeo, hext, hφ, hext_pk, hacc⟩ hbx hbp hlp hlq hz0 hz8
    · refine loopMem_of_cut V K UW (w := w) (u := u) hctx hlen hsp ?_
      simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals (have := Nat.mul_le_mul_left mB (Nat.mul_le_mul_left 3 hφg); simp only [sMeas]; lia)
  |
    scallK hc.stepc.quick with (⟨y.S, y.B, y.fe, xc, σc, φc, y.e, y.lo, y.lim, ⟨p, q, y.a.d⟩⟩ : KArgs V HHD)
      (frame := F1)
    case hmem =>
      simp only [KAt, KCells, StoreCells2]; rw [← h15s]
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hbx, hbp, h12, hlp, hlq⟩
    case hrep => exact hrep
    case hn => show φc ≤ n; lia
    case htop => show φc ≤ fuelTop; lia
    case hlo => exact hlo
    case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact hacc
    case hxacc => trivial
    case harea =>
      have := harea.below (n := 112) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (lazyLC.out_end_of V K UW hg' h14 h15 hkept (any_absorb hm')))
    case hret =>
      intro s1 o σ1 x1 φ1 hq hres hrep1 hgeo1 hext1 hφ1 hext1_pk
      simp only [KAt]
      have hdq := lq_run (j := j) hq
      have hφg1 : φ1 ≤ g.φ := Nat.le_trans hφ1 hφg
      have hφ1c : φ1 ≤ φc := hφ1
      xrun hk
      all_goals first
      |
        have ho : o = some true := ob_one hres (by assumption)
        subst ho
        xcut (.s y g w u (.out sl σ1 x1 φ1 (.done true j)))
        · exact ⟨hctx, h13, ⟨hsp, rfl, hkept, h14, h15, h12, hS, hB, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen,
            hM.trans hdq, (by show φ1 + j ≤ y.φ + 1; lia), hrep1, hgeo.trans hgeo1, hext.trans hext1, Nat.le_trans hφ1 hφ,
            (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hacc.of_geom hgeo1⟩
        · simp only [CutMemL, FrameL]; rw [← hsp]; xsep hm
        all_goals (first | lia | (simp only [sMeas]; lia))
      |
        have ho : o = some false := ob_zero hres (by assumption)
        subst ho
        xcut (.s y g w u (.out sl σ1 x1 φ1 (.done false j)))
        · exact ⟨hctx, h13, ⟨hsp, rfl, hkept, h14, h15, h12, hS, hB, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen,
            hM.trans hdq, (by show φ1 + j ≤ y.φ + 1; lia), hrep1, hgeo.trans hgeo1, hext.trans hext1, Nat.le_trans hφ1 hφ,
            (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hacc.of_geom hgeo1⟩
        · simp only [CutMemL, FrameL]; rw [← hsp]; xsep hm
        all_goals (first | lia | (simp only [sMeas]; lia))

      |
        have ho : o = none := ob_two hres (by assumption) (by assumption)
        subst ho
        have hz0' : ConLecheX86.F2.Prove.F7.Arm.HeadZ σ1 p (sl.getD 0 0#64) :=
          ConLecheX86.F2.Prove.F7.Arm.HeadZ.ext (σ := σc) hext1 hz0
        have hz8' : ConLecheX86.F2.Prove.F7.Arm.HeadZ σ1 q (sl.getD 1 0#64) :=
          ConLecheX86.F2.Prove.F7.Arm.HeadZ.ext (σ := σc) hext1 hz8
        xcut (.iter ⟨p, q, σ1, x1, φ1, g.m - j, sl.getD 0 0#64, sl.getD 1 0#64⟩)
        · exact iter_of_cont V K UW hctx h13
            ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩ (hM.trans hdq) (by lia)
            ⟨hrep1, hgeo.trans hgeo1, hext.trans hext1, Nat.le_trans hφ1 hφ,
              (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hacc.of_geom hgeo1⟩
            hbx hbp (hlp.ext hext1) (hlq.ext hext1) hz0' hz8'
        · refine loopMem_of_cut V K UW (w := w) (u := u) hctx hlen hsp ?_
          simp only [CutMemL, FrameL]; rw [← hsp]; xsep hm
        all_goals (have := Nat.mul_le_mul_left mB (Nat.mul_le_mul_left 3 hφg1); simp only [sMeas]; lia)
end RegionsV

end ConLecheX86.F2.Prove.F7.Lazy
