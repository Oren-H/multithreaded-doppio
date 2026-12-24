import ConLecheX86.F2.Prove.F7.Lazy
import ConLecheX86.Hand.Prove.F7.LazyInCode
import ConLecheX86.F2.Prove.F7.StepHead2Base
import ConLecheX86.F2.Prove.F7.StepHeadBWalk
import ConLecheX86.F2.Prove.F7.StepHeadBDone
import ConLecheX86.F2.Prove.F7.StepHeadBFind
import ConLecheX86.F2.Prove.F7.StepUnf2
import ConLecheX86.F2.Prove.F7.StepDisp2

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

theorem s_unfA {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees V K UW nu n) (xL : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs V HHD) (g : G V) (w u : BitVec 64) (sl : List (BitVec 64))
    (σc : RState) (xc : KImg V) (φc : Nat) (lim : Option Nat) :
    (cuts V K UW n xL R ra t).Region ((lazyLC V K UW n).Outcome 0 xL R ra t)
      (.s y g w u (.unfA sl σc xc φc lim)) := by
  xenter hk
  obtain ⟨hctx, h13, hslh, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, hr10,
    hM, ⟨hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hua⟩ := hpre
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
    (⟨y.S, y.B, y.fe, xc, σc, φc, y.e, y.lo, y.lim, ⟨y.a.a, y.a.d, lim⟩⟩ : KArgs V HDL)
    ?hmem ?h14 ?h15 ?hregs ?hxf ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt]; xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs =>
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hbx, h12, hr10, hla'⟩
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
    exact Runs.done (Or.inl (lazyLC.out_end_of V K UW hg' h14 h15 hkept (any_absorb hm')))
  case hret =>
    intro s1 o σ1 x1 φ1 hu hres hrep1 hgeo1 hext1 hφ1 hc1 hext1_pk
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    xrun hk
    all_goals first
    |
      obtain ⟨a₃, j, rfl, hr3, hl3⟩ := uw_ne hres (by assumption)
      have hc1 : φ1 + j ≤ φc := hc1
      xcut (.s y g w u (.quick (sl.set 0 0#64) σ1 x1 φ1 a₃ y.a.b j)) <;> try (show (_ : Nat) < _; simp only [sMeas]; lia)
      · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB, hal, hlo1, harea, hlo, hφn, hφt,
          hla, hlb⟩, (by first | exact hlen | (rw [List.length_set]; exact hlen) | simpa using hlen), hr3, hbp, hl3, hlb'.ext hext1, hM.trans (unfA_some hu),
          hrep1, hgeo.trans hgeo1, hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hacc.of_geom hgeo1⟩,
          headZ_cleared (by lia),
          (by rw [X86WP.Heap.getD_set_ne sl (i := 0) (j := 1) 0#64 0#64 (by decide)]
              exact SlHeads.headZ1 V hslh (hext.trans hext1) hrep1), (by lia)⟩
      · simp only [CutMemL, FrameL]; rw [← hsp]; xsep hm
    |
      have ho := uw_zero hrep1.1 hres (by assumption)
      subst ho
      xcut (.s y g w u (.out sl σ1 x1 φ1 .unknown)) <;> try (show (_ : Nat) < _; simp only [sMeas]; lia)
      · exact ⟨hctx, h13, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB, hal, hlo1, harea, hlo, hφn, hφt,
          hla, hlb⟩, hlen, hM.trans (unfA_none hu), ⟨hbx, hbp, hslh⟩, hrep1, hgeo.trans hgeo1, hext.trans hext1,
          Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hacc.of_geom hgeo1⟩
      · simp only [CutMemL, FrameL]; rw [← hsp]; xsep hm

end RegionsV

section RegionsV

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) (UW : ConLecheX86.F2.Prove.F7.Loop.UnfoldM)

theorem s_unfB {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees V K UW nu n) (xL : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs V HHD) (g : G V) (w u : BitVec 64) (sl : List (BitVec 64))
    (σc : RState) (xc : KImg V) (φc : Nat) (lim : Option Nat) :
    (cuts V K UW n xL R ra t).Region ((lazyLC V K UW n).Outcome 0 xL R ra t)
      (.s y g w u (.unfB sl σc xc φc lim)) := by
  xenter hk
  obtain ⟨hctx, h13, hslh, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, hr10,
    hM, ⟨hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hub⟩ := hpre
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
    (⟨y.S, y.B, y.fe, xc, σc, φc, y.e, y.lo, y.lim, ⟨y.a.b, y.a.d, lim⟩⟩ : KArgs V HDL)
    ?hmem ?h14 ?h15 ?hregs ?hxf ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt]; xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs =>
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hbp, h12, hr10, hlb'⟩
  case hxf => exact hub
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
    exact Runs.done (Or.inl (lazyLC.out_end_of V K UW hg' h14 h15 hkept (any_absorb hm')))
  case hret =>
    intro s1 o σ1 x1 φ1 hu hres hrep1 hgeo1 hext1 hφ1 hc1 hext1_pk
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    xrun hk
    all_goals first
    |
      obtain ⟨b₃, j, rfl, hr3, hl3⟩ := uw_ne hres (by assumption)
      have hc1 : φ1 + j ≤ φc := hc1
      xcut (.s y g w u (.quick (sl.set 1 0#64) σ1 x1 φ1 y.a.a b₃ j)) <;> try (show (_ : Nat) < _; simp only [sMeas]; lia)
      · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB, hal, hlo1, harea, hlo, hφn, hφt,
          hla, hlb⟩, (by first | exact hlen | (rw [List.length_set]; exact hlen) | simpa using hlen), hbx, hr3, hla'.ext hext1, hl3, hM.trans (unfB_some hu),
          hrep1, hgeo.trans hgeo1, hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hacc.of_geom hgeo1⟩,
          (by rw [X86WP.Heap.getD_set_ne sl (i := 1) (j := 0) 0#64 0#64 (by decide)]
              exact SlHeads.headZ0 V hslh (hext.trans hext1) hrep1),
          headZ_cleared (by lia), (by lia)⟩
      · simp only [CutMemL, FrameL]; rw [← hsp]; xsep hm
    |
      have ho := uw_zero hrep1.1 hres (by assumption)
      subst ho
      xcut (.s y g w u (.out sl σ1 x1 φ1 .unknown)) <;> try (show (_ : Nat) < _; simp only [sMeas]; lia)
      · exact ⟨hctx, h13, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB, hal, hlo1, harea, hlo, hφn, hφt,
          hla, hlb⟩, hlen, hM.trans (unfB_none hu), ⟨hbx, hbp, hslh⟩, hrep1, hgeo.trans hgeo1, hext.trans hext1,
          Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hacc.of_geom hgeo1⟩
      · simp only [CutMemL, FrameL]; rw [← hsp]; xsep hm

end RegionsV

end ConLecheX86.F2.Prove.F7.Lazy
