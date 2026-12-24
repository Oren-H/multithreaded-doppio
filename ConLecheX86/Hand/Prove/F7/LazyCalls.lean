import ConLecheX86.Hand.Prove.F7.LazyLoop441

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

section CallRegions

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) (UW : ConLecheX86.F2.Prove.F7.Loop.UnfoldM)

set_option maxHeartbeats 4000000 in
/-- **The call on `a`**: a fold calls `defeq` and its verdict is returned; none: on to `b`'s tests. -/
theorem r_raCall {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hc : Callees V K UW nu n) (x : KArgs V HHD) (R : SepProp)
    (ra : Int64) (t : MachineData) (g : G V) :
    (cuts V K UW n x R ra t).Region ((lazyLC V K UW n).Outcome 0 x R ra t) (.raCall g) := by
  xenter hk
  obtain ⟨⟨hsp, hal, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hB, hφn, hφt, hlim, hge, harea, hacc, hrep, hgeo,
    hext, hφx, hext_pk, hla, hlb, hφm⟩, hfull, hslw⟩ := hpre
  have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have hB' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  have hsl : cStackSlack = 331776 := rfl
  have hA2 := harea.2.1
  have hst : s.regs.rsp.toBitVec.toNat + 104 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 104) % 2 ^ 64 := by
      rw [hsp, BitVec.toNat_add]; rfl
    lia
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 112) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hsr : X86WP.RdOK s.regs.rsp.toBitVec 112 := by
    have := (harea.guard (slack := 104) (by lia)).1
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hacc0 : KAcc V x.S x.B g.xi := hacc.of_geom hgeo
  have hLR : LoopRegs V n x t g s := ⟨hsp, hal, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hB, hφn, hφt, hlim, hge,
    harea, hacc, hrep, hgeo, hext, hφx, hext_pk, hla, hlb, hφm⟩
  simp only [LoopMem, knotWords_unf] at hmem ⊢
  rw [← hS'] at hmem ⊢
  xrun hk
  xcallK2 hc.rnat with { x with x := g.xi, σ := g.σ, φ := g.φ, a := (⟨g.a, x.a.d⟩ : HD) } (frame := F1)
  case hmem =>
    simp only [kAt_unf, knotWords_unf]
    rw [← hS']
    xent
  case h14 => exact hS'
  case h15 => exact hB'
  case hregs => exact (show _ ∧ _ ∧ _ from ⟨hbx, h12, hla⟩)
  case hrep => exact hrep
  case hn => show g.φ ≤ n; lia
  case htop => show g.φ ≤ fuelTop; lia
  case hlo => exact hlim
  case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hacc => exact hacc0
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (lazyLC.out_end_of V K UW hg' h14 h15 hkept ?_))
    repeat (first | with_reducible exact hm' | replace hm' := any_absorb hm')
  case hret =>
    intro s2 o2 σ2 x2 φ2 hq2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
    dsimp only at hq2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
    simp only [kAt_unf, knotWords_unf]
    rw [← hS']
    have hG2 : KGeom V x.x x2 := hgeo.trans hgeo2
    have hX2 : x.σ.store.Ext σ2.store := hext.trans hext2
    have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext2 hext_pk hext2_pk)
    have hacc2 : KAcc V x.S x.B x2 := hacc.of_geom hG2
    have hla2 : LiveE σ2.store g.a := hla.ext hext2
    have hlb2 : LiveE σ2.store g.b := hlb.ext hext2
    xrun hk
    case h.hf.h.h.h =>
      rename_i hnz
      obtain ⟨a2, rfl, hra, hla2'⟩ := oh_nz hres2 hnz
      xcallK2 hc.knot with { x with x := x2, σ := σ2, φ := φ2, a := (⟨a2, g.b, x.a.d⟩ : HHD) } (frame := F2)
      case hmem =>
        simp only [kAt_unf, knotWords_unf]
        rw [← hS']
        xent
      case h14 => exact hS'
      case h15 => exact hB'
      case hregs => exact (show _ ∧ _ ∧ _ ∧ _ ∧ _ from ⟨hra, hbp, h12, hla2', hlb2⟩)
      case hrep => exact hrep2
      case hn => show φ2 ≤ n; lia
      case htop => show φ2 ≤ fuelTop; lia
      case hlo => exact hlim
      case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hacc => exact hacc2
      case hxacc => trivial
      case harea => exact harea'
      case hal => exact hal
      case hdf => rfl
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (lazyLC.out_end_of V K UW hg' h14 h15 hkept ?_))
        repeat (first | with_reducible exact hm' | replace hm' := any_absorb hm')
      case hret =>
        intro s3 v3 σ3 x3 φ3 hq3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        dsimp only at hq3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        simp only [kAt_unf, knotWords_unf]
        rw [← hS']
        xrun hk
        xend
        refine ld_ret80 V K UW (w0 := g.w0) (w8 := g.w8) (.verdict v3) σ3 x3 φ3 hsp (by lia) (by lia)
          (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) rfl ⟨rfl, rfl, rfl, h13, h14, h15⟩
          hkept ?_ hres3 hrep3 (hG2.trans hgeo3) (hX2.trans hext3) (by lia) (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk) ?_
        · rw [hfull]; exact fo_a hq2 hq3
        · simp only [knotWords_unf]
          rw [← hS']
          xsep hm
    case ht =>
      rename_i hz
      have ho2 := oh_zero hrep2.1 hres2 hz
      subst ho2
      xcut (.foldb ⟨g.a, g.b, σ2, x2, φ2, g.m, g.w0, g.w8⟩)
      · refine ⟨loopRegs_next V (w0' := g.w0) (w8' := g.w8) hLR rfl hbx hbp rfl rfl rfl rfl rfl hkept hrep2 hgeo2 hext2 hφ2 hext2_pk hla2 hlb2 (by lia), ?_,
          hslw.1.ext hext2, hslw.2.ext hext2⟩
        rw [hfull]; exact fo_na hq2
      · show m ⊨ LoopMem V x R ra t _ _
        simp only [LoopMem, knotWords_unf]
        rw [← hS']
        xsep hm
      · show 2 ^ 36 * (3 * φ2 + 2) + 1 < 2 ^ 36 * (3 * g.φ + 2) + 2; lia

set_option maxHeartbeats 4000000 in
/-- **The call on `b`**: a fold calls `defeq` and its verdict is returned; none: to the step. -/
theorem r_rbCall {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hc : Callees V K UW nu n) (x : KArgs V HHD) (R : SepProp)
    (ra : Int64) (t : MachineData) (g : G V) :
    (cuts V K UW n x R ra t).Region ((lazyLC V K UW n).Outcome 0 x R ra t) (.rbCall g) := by
  xenter hk
  obtain ⟨⟨hsp, hal, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hB, hφn, hφt, hlim, hge, harea, hacc, hrep, hgeo,
    hext, hφx, hext_pk, hla, hlb, hφm⟩, hfull, hslw⟩ := hpre
  have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have hB' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  have hsl : cStackSlack = 331776 := rfl
  have hA2 := harea.2.1
  have hst : s.regs.rsp.toBitVec.toNat + 104 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 104) % 2 ^ 64 := by
      rw [hsp, BitVec.toNat_add]; rfl
    lia
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 112) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hsr : X86WP.RdOK s.regs.rsp.toBitVec 112 := by
    have := (harea.guard (slack := 104) (by lia)).1
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hacc0 : KAcc V x.S x.B g.xi := hacc.of_geom hgeo
  have hLR : LoopRegs V n x t g s := ⟨hsp, hal, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hB, hφn, hφt, hlim, hge,
    harea, hacc, hrep, hgeo, hext, hφx, hext_pk, hla, hlb, hφm⟩
  simp only [LoopMem, knotWords_unf] at hmem ⊢
  rw [← hS'] at hmem ⊢
  xrun hk
  xcallK2 hc.rnat with { x with x := g.xi, σ := g.σ, φ := g.φ, a := (⟨g.b, x.a.d⟩ : HD) } (frame := F1)
  case hmem =>
    simp only [kAt_unf, knotWords_unf]
    rw [← hS']
    xent
  case h14 => exact hS'
  case h15 => exact hB'
  case hregs => exact (show _ ∧ _ ∧ _ from ⟨hbp, h12, hlb⟩)
  case hrep => exact hrep
  case hn => show g.φ ≤ n; lia
  case htop => show g.φ ≤ fuelTop; lia
  case hlo => exact hlim
  case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hacc => exact hacc0
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (lazyLC.out_end_of V K UW hg' h14 h15 hkept ?_))
    repeat (first | with_reducible exact hm' | replace hm' := any_absorb hm')
  case hret =>
    intro s2 o2 σ2 x2 φ2 hq2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
    dsimp only at hq2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
    simp only [kAt_unf, knotWords_unf]
    rw [← hS']
    have hG2 : KGeom V x.x x2 := hgeo.trans hgeo2
    have hX2 : x.σ.store.Ext σ2.store := hext.trans hext2
    have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext2 hext_pk hext2_pk)
    have hacc2 : KAcc V x.S x.B x2 := hacc.of_geom hG2
    have hla2 : LiveE σ2.store g.a := hla.ext hext2
    have hlb2 : LiveE σ2.store g.b := hlb.ext hext2
    xrun hk
    case h.hf.h.h.h =>
      rename_i hnz
      obtain ⟨a2, rfl, hra, hla2'⟩ := oh_nz hres2 hnz
      xcallK2 hc.knot with { x with x := x2, σ := σ2, φ := φ2, a := (⟨g.a, a2, x.a.d⟩ : HHD) } (frame := F2)
      case hmem =>
        simp only [kAt_unf, knotWords_unf]
        rw [← hS']
        xent
      case h14 => exact hS'
      case h15 => exact hB'
      case hregs => exact (show _ ∧ _ ∧ _ ∧ _ ∧ _ from ⟨hbx, hra, h12, hla2, hla2'⟩)
      case hrep => exact hrep2
      case hn => show φ2 ≤ n; lia
      case htop => show φ2 ≤ fuelTop; lia
      case hlo => exact hlim
      case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hacc => exact hacc2
      case hxacc => trivial
      case harea => exact harea'
      case hal => exact hal
      case hdf => rfl
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (lazyLC.out_end_of V K UW hg' h14 h15 hkept ?_))
        repeat (first | with_reducible exact hm' | replace hm' := any_absorb hm')
      case hret =>
        intro s3 v3 σ3 x3 φ3 hq3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        dsimp only at hq3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        simp only [kAt_unf, knotWords_unf]
        rw [← hS']
        xrun hk
        xend
        refine ld_ret80 V K UW (w0 := g.w0) (w8 := g.w8) (.verdict v3) σ3 x3 φ3 hsp (by lia) (by lia)
          (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) rfl ⟨rfl, rfl, rfl, h13, h14, h15⟩
          hkept ?_ hres3 hrep3 (hG2.trans hgeo3) (hX2.trans hext3) (by lia) (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk) ?_
        · rw [hfull]; exact fb_b hq2 hq3
        · simp only [knotWords_unf]
          rw [← hS']
          xsep hm
    case ht =>
      rename_i hz
      have ho2 := oh_zero hrep2.1 hres2 hz
      subst ho2
      xcut (.step ⟨g.a, g.b, σ2, x2, φ2, g.m, g.w0, g.w8⟩)
      · refine ⟨loopRegs_next V (w0' := g.w0) (w8' := g.w8) hLR rfl hbx hbp rfl rfl rfl rfl rfl hkept hrep2 hgeo2 hext2 hφ2 hext2_pk hla2 hlb2 (by lia), ?_,
          hslw.1.ext hext2, hslw.2.ext hext2⟩
        rw [hfull]; exact fb_n hq2
      · show m ⊨ LoopMem V x R ra t _ _
        simp only [LoopMem, knotWords_unf]
        rw [← hS']
        xsep hm
      · show 2 ^ 36 * (3 * φ2 + 1) < 2 ^ 36 * (3 * g.φ + 2); lia

end CallRegions

end ConLecheX86.F2.Prove.F7.Lazy
