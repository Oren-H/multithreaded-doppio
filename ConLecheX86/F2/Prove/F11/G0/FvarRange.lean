import ConLecheX86.F2.Prove.F11.G0.FvarRangeGo
import ConLecheX86.Prove.F11.G0.FvarRange
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.G0.FvarRange
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0
open ConLecheX86.Prove.F11.G0.Fvar
open ConLecheX86.Prove.F11.G0.FvarGo (fvKind FvSlot open1 absorb1)
open ConLecheX86.Prove.F11.G0.FvarRange (eOf wpS_open1f area_top2 WrapMem call_wrap)

open ConLecheX86.F2.Prove.F11.G0.FvarRangeCode ConLecheX86.F2.Prove.F11.G0.FvarGo
open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost]

theorem pre_eqf {σ : Type} [IndCtx σ] (x : FArgs σ) (t : MachineData) : (fvarRangeC σ).pre x t =
    (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.img.us ∗ WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.mws ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) := rfl

theorem cuts_pre_go {σ : Type} [IndCtx σ] (x : FArgs σ) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : BitVec 32) (a : List (BitVec 64)) (s : MachineData) : (cuts x R ra t).pre (.go g a) s = GoOK x t g a s := rfl

theorem cuts_mem_go {σ : Type} [IndCtx σ] (x : FArgs σ) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : BitVec 32) (a : List (BitVec 64)) (s : MachineData) (m : DataMem) :
    (cuts x R ra t).mem (.go g a) s m = SepProp.Satisfies (GoMem x R ra t g a) m := rfl

set_option maxHeartbeats 4000000 in
theorem r_top {σ : Type} [IndCtx σ] {k : Nat} (hk : XInfixAt code k)
    (hwrap : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (x : FArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region ((fvarRangeC σ).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, hal, hargs, hacc, hrR⟩ := hpre
  obtain ⟨⟨hwf, har⟩, hve, hml, hstl, hwb, hlo16, hlim⟩ := id hargs
  obtain ⟨hB, h56, h532, h928, hW, hSA⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h15] at hB
  rw [← h14] at h56 h532 h928
  have he32 : eOf t < 2 ^ 32 := Nat.mod_lt _ (by decide)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hve
  obtain ⟨hs1, hs2⟩ := viewE_span hwf har hv
  have hw3 := units_e_ge v
  have hlen := har.len
  have hs2' : eOf t + (Node.e v).units ≤ x.img.us.length := hs2
  have hE : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = eOf t := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hrdi, Nat.mod_eq_of_lt (by omega)]
  have hix : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat < x.img.us.length := by
    rw [hE]; omega
  have hr8 := t.regs.rsp.toBitVec.isLt
  have hlo := x.lo.isLt
  have hB' : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hB
  have hal' : t.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [← hsp]; exact hal
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat := by rw [hsp]
  have hsN' : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hWs : WrOK (s.regs.rsp.toBitVec - 16#64) 24 := by
    have hw := hSA.2.2
    exact hw.within (by rw [← hsN]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have hrdiE : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) = BitVec.ofNat 64 (eOf t) := by
    apply BitVec.eq_of_toNat_eq; rw [hE, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [pre_eqf]
  unfold WalkCells
  rw [← h14, ← h15, ← hsp]
  rw [area_top2 x.lo s.regs.rsp.toBitVec (by rw [hsp]; exact hlo16)]
  xrun hk
  ·
    rename_i hfv hnc
    have hnc' : x.gen.toNat + 1 < 2 ^ 32 := by
      have := of_decide_eq_false hnc; omega
    obtain ⟨hmo, hst, -⟩ := memo_bump hstl hnc'
    fcutm (Cut.go (x.gen + 1#32) x.mws)
    · rw [cuts_pre_go]
      unfold GoOK
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, hal', hargs, hacc, hml, hmo _ _ (by decide), hst⟩
      · xnormt; rw [hsp]
      · xnormt; exact hrdiE
      · fxr hbp
      · fxr h12
      · fxr h13
      · fxr h14
      · fxr h15
      · fxr hdf
      · fxr hkept.1
      · fxr hkept.2.1
      · fxr hkept.2.2.1
      · fxr hkept.2.2.2
    · rw [cuts_mem_go]
      unfold GoMem WalkCells
      rw [← hsp, ← h14, ← h15, ← hbx]
      xsep hm
    · show 0 < 1
      decide
  ·
    rename_i hz _
    xend
    have hfz : (IndCtx.store x.s).hasFV (eOf t) = false := by
      have h1 := bit8_clr32 hz
      rw [hE] at h1
      have h2 := ConLecheX86.F2.Prove.F11.G0.Fvar.fvbit_iff har hv
      cases hh : (IndCtx.store x.s).hasFV (eOf t)
      · rfl
      · exact absurd (h2.2 hh) h1
    have h0 := (fvP_zero_iff hwf.toWF _ hve).2 hfz
    refine fr_ret x.gen x.mws ?_ ?_ ?_ ?_ hml hstl ⟨_, fvarB_run hwf.toWF hve he32, by xnormt; rw [h0]; try rfl⟩ ?_
    · xnormt; rw [hsp]
    · fxr hdf
    · exact ⟨by fxr hbx, by fxr hbp, by fxr h12, by fxr h13, by fxr h14, by fxr h15⟩
    · exact ⟨by fxr hkept.1, by fxr hkept.2.1, by fxr hkept.2.2.1, by fxr hkept.2.2.2⟩
    · show m ⊨ _
      unfold StackMem Arena WalkCells
      rw [area_top2 x.lo t.regs.rsp.toBitVec (by omega), ← hsp, ← h14, ← h15]
      xsep hm
  ·
    rename_i hfv hc
    have e16 : s.regs.rsp.toBitVec - 8#64 - 8#64 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
    have hstk0 : StackAt 0 (s.regs.rsp.toBitVec - 8#64 - 8#64) := by
      unfold StackAt
      rw [show s.regs.rsp.toBitVec - 8#64 - 8#64 - BitVec.ofNat 64 0 = s.regs.rsp.toBitVec - 16#64 by bv_omega]
      exact ⟨RdOK.of_wr (hWs.within (by simp)), hWs.within (by simp)⟩
    refine wpS_conseq (M' := Satisfies (WrapMem (s.regs.rsp.toBitVec - 8#64)
      (((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
          memRegion x.lo ((s.regs.rsp.toBitVec - 16#64).toNat - x.lo.toNat)) ∗ R))
      s.regs.r14.toBitVec x.wbase (x.gen + 1#32) x.mws))
      (fun m hm => by unfold WrapMem; rw [e16]; xsep hm) ?_
    refine call_wrap hwrap (by xtgt) (hS := by xnormt; try rfl) (hdf := by fxr hdf) (hT14 := by xnormt; try rfl)
      (hal := by rw [hsN']; omega) hstk0 hml hwb hW h532 h928 ?_
    intro ms' hrd
    unfold WrapMem
    rw [e16]
    xrun hk
    have hwr := memo_wrap hml
    fcutm (Cut.go 1#32 (ConLecheX86.Prove.Walk.clearStamps x.mws))
    · rw [cuts_pre_go]
      unfold GoOK
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, hal', hargs, hacc,
        by rw [length_clearStamps]; exact hml, hwr.1 _ _ (by decide), hwr.2.1⟩
      · xnormt; rw [hsp]
      · xnormt; rw [hrd]; xnormt; exact hrdiE
      · fxr hbp
      · fxr h12
      · fxr h13
      · fxr h14
      · fxr h15
      · xnormt; try rfl
      · fxr hkept.1
      · fxr hkept.2.1
      · fxr hkept.2.2.1
      · fxr hkept.2.2.2
    · rw [cuts_mem_go]
      unfold GoMem WalkCells
      rw [← hsp, ← h14, ← h15, ← hbx]
      xsep hm
    · show 0 < 1
      decide

theorem ib_fvar_range_meets_of {σ : Type} [IndCtx σ] {k : Nat} (hk : XInfixAt code k)
    (hfvr : ∀ n, (fvrGoC n).Meets 0 (Kraken.Labels.label! "ib_fvr_go"))
    (hwrap : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    (fvarRangeC σ).Meets 0 (Kraken.Labels.label! "ib_fvar_range") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun
      | .entry => r_top hk hwrap x R ra t
      | .go g a => r_go hk hfvr x R ra t g a) .entry rfl
    ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc,
      hstk.ret (by decide)⟩ hmem

theorem ib_fvar_range_meets {σ : Type} [IndCtx σ] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_fvar_range k)
    (hwrap : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    (fvarRangeC σ).Meets 0 (Kraken.Labels.label! "ib_fvar_range") :=
  ib_fvar_range_meets_of (code_eq_text ▸ hk) (fvr_go_meets_f2 hk) hwrap

end ConLecheX86.F2.Prove.F11.G0.FvarRange
