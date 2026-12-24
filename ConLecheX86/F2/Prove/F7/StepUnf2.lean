import ConLecheX86.F2.Prove.F7.StepBase2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Step
open_if_ns ConLecheX86.Prove

open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm
open ConLecheX86.F2.Prove.F7.Loop (UnfoldM stepUC uwlC HDL limW resUW costUW wpS_callKJ)

section Regions

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) (UW : UnfoldM)

theorem r_unfA {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees V K UW nu n) (y : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (sl : List (BitVec 64))
    (σc : RState) (xc : KImg V) (φc : Nat) :
    (cuts V K UW n y R ra t).Region ((stepUC V K UW n).Outcome 0 y R ra t) (.unfA sl σc xc φc) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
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
  simp only [CutMem] at hmem ⊢
  rw [← hsp] at hmem ⊢
  xrun hk
  refine wpS_callKJ _ (F := ?F1) (by xtgt) hc.uwl
    (⟨y.S, y.B, y.fe, xc, σc, φc, y.e, y.lo, y.lim, ⟨y.a.a, y.a.d, none⟩⟩ : KArgs V HDL)
    ?hmem ?h14 ?h15 ?hregs ?hxf ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt]; xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs =>
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hbx, h12, rfl, hla'⟩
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
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (any_absorb hm')))
  case hret =>
    intro s1 o σ1 x1 φ1 hu hres hrep1 hgeo1 hext1 hφ1 _ hext1_pk
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    xrun hk
    ·
      obtain ⟨a₃, j₁, rfl, hr3, hl3⟩ := uwOut_ne hres (by assumption)
      xcut (.quick sl σ1 x1 φ1 a₃ y.a.b)
      · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB, hal, hlo1, harea, hlo, hφn, hφt,
          hla, hlb⟩, hlen, hr3, hbp, hl3, hlb'.ext hext1, hM.trans (contU_some hu),
          hrep1, hgeo.trans hgeo1, hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hacc.of_geom hgeo1⟩
      · simp only [CutMem]; rw [← hsp]; xsep hm
    ·
      have ho := uwOut_zero hrep1.1 hres (by assumption)
      subst ho
      xcut (.out sl σ1 x1 φ1 .unknown)
      · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB, hal, hlo1, harea, hlo, hφn, hφt,
          hla, hlb⟩, hlen, hM.trans (contU_none hu), rfl, hrep1, hgeo.trans hgeo1, hext.trans hext1,
          Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hacc.of_geom hgeo1⟩
      · simp only [CutMem]; rw [← hsp]; xsep hm

theorem r_unfB {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees V K UW nu n) (y : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (sl : List (BitVec 64))
    (σc : RState) (xc : KImg V) (φc : Nat) :
    (cuts V K UW n y R ra t).Region ((stepUC V K UW n).Outcome 0 y R ra t) (.unfB sl σc xc φc) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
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
  simp only [CutMem] at hmem ⊢
  rw [← hsp] at hmem ⊢
  xrun hk
  refine wpS_callKJ _ (F := ?F1) (by xtgt) hc.uwl
    (⟨y.S, y.B, y.fe, xc, σc, φc, y.e, y.lo, y.lim, ⟨y.a.b, y.a.d, none⟩⟩ : KArgs V HDL)
    ?hmem ?h14 ?h15 ?hregs ?hxf ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt]; xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs =>
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hbp, h12, rfl, hlb'⟩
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
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (any_absorb hm')))
  case hret =>
    intro s1 o σ1 x1 φ1 hu hres hrep1 hgeo1 hext1 hφ1 _ hext1_pk
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    xrun hk
    ·
      obtain ⟨b₃, j₁, rfl, hr3, hl3⟩ := uwOut_ne hres (by assumption)
      xcut (.quick sl σ1 x1 φ1 y.a.a b₃)
      · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB, hal, hlo1, harea, hlo, hφn, hφt,
          hla, hlb⟩, hlen, hbx, hr3, hla'.ext hext1, hl3, hM.trans (contV_some hu),
          hrep1, hgeo.trans hgeo1, hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hacc.of_geom hgeo1⟩
      · simp only [CutMem]; rw [← hsp]; xsep hm
    ·
      have ho := uwOut_zero hrep1.1 hres (by assumption)
      subst ho
      xcut (.out sl σ1 x1 φ1 .unknown)
      · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB, hal, hlo1, harea, hlo, hφn, hφt,
          hla, hlb⟩, hlen, hM.trans (contV_none hu), rfl, hrep1, hgeo.trans hgeo1, hext.trans hext1,
          Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hacc.of_geom hgeo1⟩
      · simp only [CutMem]; rw [← hsp]; xsep hm

theorem r_same {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees V K UW nu n) (hfv : ViewFindStable V) (y : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (sl : List (BitVec 64))
    (σc : RState) (xc : KImg V) (φc : Nat) :
    (cuts V K UW n y R ra t).Region ((stepUC V K UW n).Outcome 0 y R ra t) (.same sl σc xc φc) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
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
  simp only [CutMem] at hmem ⊢
  rw [← hsp] at hmem ⊢
  xrun hk
  refine wpS_callKJ _ (F := ?F1) (by xtgt) hc.uwl
    (⟨y.S, y.B, y.fe, xc, σc, φc, y.e, y.lo, y.lim, ⟨y.a.a, y.a.d, none⟩⟩ : KArgs V HDL)
    ?hmem ?h14 ?h15 ?hregs ?hxf ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt]; xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs =>
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hbx, h12, rfl, hla'⟩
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
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (any_absorb hm')))
  case hret =>
  intro s1 o1 σ1 x1 φ1 hu1 hres1 hrep1 hgeo1 hext1 hφ1 _ hext1_pk
  simp only [ConLecheX86.F2.Prove.F7.KAt]
  xrun hk
  ·
    obtain ⟨a₃, j₁, rfl, hr3, hl3⟩ := uwOut_ne hres1 (by assumption)
    refine wpS_callKJ _ (F := ?F2) (by xtgt) hc.uwl
      (⟨y.S, y.B, y.fe, x1, σ1, φ1, y.e, y.lo, y.lim, ⟨y.a.b, y.a.d, none⟩⟩ : KArgs V HDL)
      ?hmem ?h14 ?h15 ?hregs ?hxf ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt]; xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hbp, h12, rfl, hlb'.ext hext1⟩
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
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (any_absorb hm')))
    case hret =>
    intro s2 o2 σ2 x2 φ2 hu2 hres2 hrep2 hgeo2 hext2 hφ2 _ hext2_pk
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    xrun hk
    ·
      obtain ⟨b₃, j₂, rfl, hr4, hl4⟩ := uwOut_ne hres2 (by assumption)
      xcut (.quick sl σ2 x2 φ2 a₃ b₃)
      · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB, hal, hlo1, harea, hlo, hφn, hφt,
          hla, hlb⟩, hlen, hr3, hr4, hl3.ext hext2, hl4, hM.trans (contS_some_some hu1 hu2), hrep2,
          hgeo.trans (hgeo1.trans hgeo2), hext.trans (hext1.trans hext2), Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ), (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext (hext1.trans hext2) hext_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)),
          hacc.of_geom (hgeo1.trans hgeo2)⟩
      · simp only [CutMem]; rw [← hsp]; xsep hm
    ·
      have ho := uwOut_zero hrep2.1 hres2 (by assumption)
      subst ho
      xcut (.out sl σ2 x2 φ2 .unknown)
      · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB, hal, hlo1, harea, hlo, hφn, hφt,
          hla, hlb⟩, hlen, hM.trans (contS_some_none hu1 hu2), rfl, hrep2, hgeo.trans (hgeo1.trans hgeo2),
          hext.trans (hext1.trans hext2), Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ), (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext (hext1.trans hext2) hext_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)), hacc.of_geom (hgeo1.trans hgeo2)⟩
      · simp only [CutMem]; rw [← hsp]; xsep hm
  ·
    have ho := uwOut_zero hrep1.1 hres1 (by assumption)
    subst ho
    xcut (.out sl σ1 x1 φ1 .unknown)
    · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB, hal, hlo1, harea, hlo, hφn, hφt,
        hla, hlb⟩, hlen, hM.trans (contS_none hu1), rfl, hrep1, hgeo.trans hgeo1, hext.trans hext1,
        Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hacc.of_geom hgeo1⟩
    · simp only [CutMem]; rw [← hsp]; xsep hm

end Regions

end ConLecheX86.F2.Prove.F7.Step
