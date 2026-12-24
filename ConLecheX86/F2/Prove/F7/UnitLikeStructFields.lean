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
theorem r_fields {k : Nat} (hk : XInfixAt UnitLikeStruct.codeX k) (n f : Nat) (hV : CtxFree (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (hip : (isPropC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "is_prop_type"))
    (hul : (unitLikeLoopC W K n f).Meets 0 (Kraken.Labels.label! "unit_like_loop"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (j dc cur : Nat) (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat) :
    (cuts W K n f x R ra t).Region ((unitLikeStructC W K n f).Outcome 0 x R ra t)
      (.fields j dc cur σc xc φc) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hS14, hB15, hal, hlim, harea, hlo, hφn, hφt⟩, hbx, hbp, h12, hmod, hrep,
    hgeo, hext, hφc, hext_pk, hcur, hacc⟩ := hpre
  have hb := t_of_s hsp
  have ht48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by rw [hsp]; exact sub40_toNat (by lia)
  have hS : x.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : x.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  have hc32 : cur < 2 ^ 32 := hcur.lt32 hrep.1.wf
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hcur
  obtain ⟨htag1, hfl1, hw1, hw2, hw32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hrep.1 hv
  have hbxr : s.regs.rbx.toBitVec.toNat + 2 < xc.img.us.length := by rw [hbx]; lia
  have hB1 : RdOK s.regs.r15.toBitVec (4 * xc.img.us.length) := by
    rw [← hB]; exact hacc.1.2.1
  have hφn' : x.φ ≤ n := Nat.le_trans hφn (Nat.min_le_left _ _)
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 48) (by unfold cStackSlack at hlo; lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hneed0 : x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
  obtain ⟨hsr, hsw⟩ : StackAt 40 t.regs.rsp.toBitVec := harea.guard (by unfold cStackSlack at hlo; lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
  rw [← hsp]
  simp only [FrameS, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
  simp only [hS, hB]
  xrun hk
  ·
    rename_i hj0 h7
    simp only [hbx] at h7
    have hte := ConLecheX86.F2.Prove.F7.FormerSortLoop.tag_of hrep.1.arena hv (by decide) h7
    obtain ⟨dom, body, rfl⟩ : ∃ a b, v = .forallE a b := by
      cases v <;> simp [tagOf] at hte <;> exact ⟨_, _, rfl⟩
    have hpk : xc.img.us.getD (cur + 1) 0 = BitVec.ofNat 32 dom := hfl1.1
    obtain ⟨hdw, hbw, hld, hlb⟩ := FormerSortLoop.forall_kids2 hrep.1.wf hv
    have hd32 : dom < 2 ^ 32 := Nat.lt_trans hdw hw32
    have hb32 : body < 2 ^ 32 := Nat.lt_trans hbw hw32
    obtain ⟨j', rfl⟩ := pos_of_ne h12 hj0
    have hdom : (BitVec.setWidth 64 (xc.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat = dom := by
      rw [hbx]; exact unit_val hpk hd32
    xcallK2 hip with (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x xc σc φc (⟨dom, dc⟩ : HD)) (frame := F1)
    case hmem =>
      simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      simp only [hS, hB]
      xent
    case h14 => exact hS.symm
    case h15 => exact hB.symm
    case hregs =>
      refine ⟨?_, hbp, hld⟩
      first | exact hdom | exact FormerSortLoop.zext32 hdom hd32
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφc hφn'
    case htop => exact Nat.le_trans hφc hφt
    case hlo => exact hlo
    case hneed => exact hneed0
    case hacc => exact hacc
    case hxacc => trivial
    case harea => exact harea8
    case hal => exact hal0
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (FormerSortLoop.end_any hm' (by xent))))
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      have hG1 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x x1 := hgeo.trans hgeo1
      have hX1 : ExtC x.σ.store σ1.store := hext.snoc hext1
      have hX1_pk := KPadsKept.transC hext (.of_ext hext1) hext_pk hext1_pk
      have hΦ1 : φ1 ≤ x.φ := Nat.le_trans hφ1 hφc
      have hacc1 : KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x1 := hacc.of_geom hgeo1
      simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      simp only [hS, hB]
      xrun hk
      ·
        rename_i hb1
        have hv1 := resB_true hres1 hb1
        subst hv1
        xcut (.opn (j' + 1) dc cur dom body σ1 x1 φ1)
        · refine ⟨⟨hsp, rfl, hkept, h14, h15, hS14, hB15, hal, hlim, harea, hlo, hφn, hφt⟩, hbx, hbp, h12,
            (by first | exact hdom | exact FormerSortLoop.zext32 hdom hd32), Nat.succ_pos _, hext1.viewE? hv, ?_, hrep1, hG1, hX1, hΦ1, hX1_pk, hld.ext hext1, hacc1⟩
          exact hmod.go (fields_prop hv hm1) hext1
        · rw [← hsp]
          simp only [FrameS, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
          simp only [hS, hB]
          xsep hm
        · show 2 * (j' + 1) - 1 < 2 * (j' + 1)
          lia
      ·
        rename_i hb1
        have hv1 := resB_false hres1 hb1
        subst hv1
        xcallK2 hul with (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x1 σ1 φ1 (⟨dom, dc⟩ : HD)) (frame := F2)
        case hmem =>
          simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
          simp only [hS, hB]
          xent
        case h14 => exact hS.symm
        case h15 => exact hB.symm
        case hregs =>
          refine ⟨?_, hbp, hld.ext hext1⟩
          first | exact hdom | exact FormerSortLoop.zext32 hdom hd32
        case hrep => exact hrep1
        case hn => exact Nat.le_trans hΦ1 hφn
        case htop => exact Nat.le_trans hΦ1 hφt
        case hlo => exact hlo
        case hneed => exact hneed0
        case hacc => exact hacc1
        case hxacc => trivial
        case harea => exact harea8
        case hal => exact hal0
        case hdf => rfl
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (FormerSortLoop.end_any hm' (by xent))))
        case hret =>
          intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
          have hG2 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x x2 := hG1.trans hgeo2
          have hX2 : ExtC x.σ.store σ2.store := hX1.snoc hext2
          have hX2_pk := KPadsKept.transC hX1 (.of_ext hext2) hX1_pk hext2_pk
          have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hΦ1
          simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
          simp only [hS, hB]
          xrun hk
          ·
            rename_i hb2
            have hv2 := resB_true hres2 hb2
            subst hv2
            xcut (.opn (j' + 1) dc cur dom body σ2 x2 φ2)
            · refine ⟨⟨hsp, rfl, hkept, h14, h15, hS14, hB15, hal, hlim, harea, hlo, hφn, hφt⟩, hbx, hbp, h12,
                (by first | exact hdom | exact FormerSortLoop.zext32 hdom hd32), Nat.succ_pos _, (hext1.trans hext2).viewE? hv, ?_, hrep2, hG2, hX2, hΦ2, hX2_pk,
                (hld.ext hext1).ext hext2, hacc.of_geom (hgeo1.trans hgeo2)⟩
              exact hmod.go (fields_ul hv hm1 hm2) (hext1.trans hext2)
            · rw [← hsp]
              simp only [FrameS, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
              simp only [hS, hB]
              xsep hm
            · show 2 * (j' + 1) - 1 < 2 * (j' + 1)
              lia
          ·
            rename_i hb2 _
            have hv2 := resB_false hres2 hb2
            subst hv2
            xend
            refine ret_out W K (SepProp.entails_refl _) false (putCtx σ2 x.σ.store.ctx) x2 φ2 hb hlim hlo ?_ rfl
              ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ⟨hmod.done (fields_no hv hm1 hm2) (hext1.trans hext2), rfl, hV.rep _ hrep2, hG2, hX2.back, hΦ2, hX2_pk⟩ hm ?_
            · rfl
            · simp only [KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
              simp only [hS, hB]
              xent
  ·
    rename_i hz
    have hj : j = 0 := by rw [← h12, hz]; rfl
    subst hj
    xend
    refine ret_out W K (SepProp.entails_refl _) true (putCtx σc x.σ.store.ctx) xc φc hb hlim hlo ?_ hdf
      ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ⟨hmod.done fields_zero (Store.Ext.refl _), rfl, hV.rep _ hrep, hgeo, hext.back, hφc, hext_pk⟩ hm ?_
    · rfl
    · simp only [KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
      simp only [hS, hB]
      xent
  ·
    rename_i hj0 h7 _
    simp only [hbx] at h7
    have hne := ConLecheX86.F2.Prove.F7.FormerSortLoop.tag_ne hrep.1.arena hv h7
    obtain ⟨j', rfl⟩ := pos_of_ne h12 hj0
    xend
    refine ret_out W K (SepProp.entails_refl _) false (putCtx σc x.σ.store.ctx) xc φc hb hlim hlo ?_ hdf
      ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨hmod.done (fields_notpi hv (fun a b he => hne (by rw [he]; rfl))) (Store.Ext.refl _), rfl, hV.rep _ hrep, hgeo, hext.back, hφc, hext_pk⟩ hm ?_
    · rfl
    · simp only [KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
      simp only [hS, hB]
      xent

end Cuts

end ConLecheX86.F2.Prove.F7.UnitLikeStruct
