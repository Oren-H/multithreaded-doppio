import ConLecheX86.Hand.Lx.UlsCode
import ConLecheX86.F2.Prove.F7.UnitLikeStructA
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecAt CRecOK KindAt ListAt BitIs kindOf ckOf
  TableAt tableAt u32At)
open ConLecheX86.F2.Prove.Env (EnvRep envFindC envFindTableC)

namespace ConLecheX86.F2.Prove.F7.UnitLikeStruct
open_if_ns ConLecheX86.Prove

section Cuts

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 8000000 in
theorem r_open {k : Nat} (hk : XInfixAt UnitLikeStruct.codeX k) (n f nd : Nat) (hnd : nd ≤ 65536)
    (hV : CtxFree (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (hfv : (ctxOpenC (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (hin : (inst1K (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (j dc cur dom body : Nat) (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat) :
    (cuts W K n f x R ra t).Region ((unitLikeStructC W K n f).Outcome 0 x R ra t)
      (.opn j dc cur dom body σc xc φc) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hS14, hB15, hal, hlim, harea, hlo, hφn, hφt⟩, hbx, hbp, h12, h13, hm0,
    hvc, hopen, hrep, hgeo, hext, hφc, hext_pk, hld, hacc⟩ := hpre
  have hb := t_of_s hsp
  have ht48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by rw [hsp]; exact sub40_toNat (by lia)
  have hS : x.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : x.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  have hc32 : cur < 2 ^ 32 := (show LiveE σc.store cur from by unfold LiveE; rw [hvc]; rfl).lt32 hrep.1.wf
  obtain ⟨hdw, hbw, -, hlb⟩ := FormerSortLoop.forall_kids2 hrep.1.wf hvc
  have hd32 : dom < 2 ^ 32 := Nat.lt_trans hdw hc32
  have hb32 : body < 2 ^ 32 := Nat.lt_trans hbw hc32
  rw [← hsp]
  simp only [FrameS]
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 48) (by unfold cStackSlack at hlo; lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hneedM : x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
  xrun hk
  xcallKF2 (show (ctxOpenK (ConLecheX86.F2.Prove.F7.KView.withEnv W) opF2 nd).Meets 0 (Kraken.Labels.label! "ctx_open") from hfv) with (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x xc σc φc (⟨dc, dom, true⟩ : OA)) (frame := F1)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    xent
  case h14 => exact hS.symm
  case h15 => exact hB.symm
  case hregs => exact ⟨hbp, FormerSortLoop.zext32 h13 hd32, ⟨fun _ => rfl, fun _ => rfl⟩, hld⟩
  case hxi => trivial
  case hxf => exact AfterOne.first _ _
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφc hφt
  case htop => exact Nat.le_trans hφc hφt
  case hlo => exact hlo
  case hneed => exact hneedM
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (FormerSortLoop.end_any hm' (by xent))))
  case hret =>
    intro s2 fv σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
    have hfv2 : s2.regs.rax.toBitVec.toNat = fv := hres2.1
    have hlfv : LiveE σ2.store fv := hres2.2
    have hdc32 : dc < 2 ^ 32 := Nat.lt_trans (openOK_opF2.openC hrep.1.wf2 hld hm2).1 (by decide)
    have hrun := RunsTo.opened openOK_opF2 hopen (hV.strict hrep) hrep.1.wf2 hld hm2
    have hrepo := hV.rep (ctxAt dc fv σc.store.ctx) hrep2
    have hc2 : ExtC σc.store (putCtx σ2 (ctxAt dc fv σc.store.ctx)).store := (ExtC.of_ext hext2).withCtx _
    have hlfo : LiveE (putCtx σ2 (ctxAt dc fv σc.store.ctx)).store fv := hlfv
    have hfv32 : fv < 2 ^ 32 := hlfv.lt32 hrep2.1.wf
    have hG2 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x x2 := hgeo.trans hgeo2
    have hX2 : ExtC x.σ.store (putCtx σ2 (ctxAt dc fv σc.store.ctx)).store := (hext.snoc hext2).withCtx _
    have hX2_pk : KPadsKept x.σ.store (putCtx σ2 (ctxAt dc fv σc.store.ctx)).store x.x.img x2.img := by
      have h0 := KPadsKept.transC hext (.of_ext hext2) hext_pk hext2_pk
      exact h0
    have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hφc
    have hacc2 : KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x2 := hacc.of_geom hgeo2
    have hv2 : σ2.store.viewE? cur = some (.forallE dom body) := hext2.viewE? hvc
    obtain ⟨-, hfl2, -, hw2, -⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hrep2.1 hv2
    have hpk : x2.img.us.getD (cur + 2) 0 = BitVec.ofNat 32 body := hfl2.2
    have hbx2 : s.regs.rbx.toBitVec.toNat + 2 < x2.img.us.length := by rw [hbx]; lia
    have hB2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := by
      rw [← hB]; exact hacc2.1.2.1
    simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
    simp only [hS, hB]
    xrun hk
    xcallK2 hin with (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x2 (putCtx σ2 (ctxAt dc fv σc.store.ctx)) φ2 (⟨body, fv, 0⟩ : HHN)) (frame := F2)
    case hmem =>
      simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      simp only [hS, hB]
      xent
    case h14 => exact hS.symm
    case h15 => exact hB.symm
    case hregs => exact ⟨by rw [hbx]; exact unit_val hpk hb32, FormerSortLoop.zext32 hfv2 hfv32, rfl,
      LiveE.extC hlb hc2, hlfo⟩
    case hrep => exact hrepo
    case hn => exact Nat.le_trans hΦ2 hφt
    case htop => exact Nat.le_trans hΦ2 hφt
    case hlo => exact hlo
    case hneed => exact hneedM
    case hacc => exact hacc2
    case hxacc => trivial
    case harea => exact harea8
    case hal => exact hal0
    case hdf => rfl
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (FormerSortLoop.end_any hm' (by xent))))
    case hret =>
      intro s3 b' σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
      have hb3 : s3.regs.rax.toBitVec.toNat = b' := hres3.1
      have hlb3 : LiveE σ3.store b' := hres3.2
      have hb'32 : b' < 2 ^ 32 := hlb3.lt32 hrep3.1.wf
      simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      simp only [hS, hB]
      xrun hk
      xcut (.fields (j - 1) (dc + 1) b' σ3 x3 φ3)
      · refine ⟨⟨hsp, rfl, hkept, h14, h15, hS14, hB15, hal, hlim, harea, hlo, hφn, hφt⟩,
          FormerSortLoop.zext32 hb3 hb'32, ?_, ?_, hrun.go (fields_step hm3) hext3, hrep3, hG2.trans hgeo3,
          hX2.snoc hext3, Nat.le_trans hφ3 hΦ2, KPadsKept.transC hX2 (.of_ext hext3) hX2_pk hext3_pk, hlb3, hacc.of_geom ((hgeo2).trans hgeo3)⟩
        · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
        · have := s.regs.r12.toBitVec.isLt
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
      · rw [← hsp]
        simp only [FrameS, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
        simp only [hS, hB]
        xsep hm
      · show 2 * (j - 1) < 2 * j - 1
        lia

end Cuts

end ConLecheX86.F2.Prove.F7.UnitLikeStruct
