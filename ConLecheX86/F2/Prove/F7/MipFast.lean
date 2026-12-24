import ConLecheX86.F2.Prove.F7.MipBase
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.MajorIsProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.MajorIsProof

/-! ## `prop_pw`'s code in `eax`, tested against a literal -/

/-- The test `cmpl $v, %eax; je ..` taken: the code `c` IS `v`. -/
theorem code_eq {r : BitVec 64} {c v : Nat} (hr : r.toNat = c) (hc : c ≤ 2) (hv : v ≤ 2)
    (h : BitVec.setWidth 32 r = BitVec.ofNat 32 v) : c = v := by
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hr] at h'
  lia

/-- The test not taken: the code `c` is not `v`. -/
theorem code_ne {r : BitVec 64} {c v : Nat} (hr : r.toNat = c)
    (h : (BitVec.setWidth 32 r == BitVec.ofNat 32 v) = false) : c ≠ v := by
  intro he
  have h1 : BitVec.setWidth 32 r = BitVec.ofNat 32 v := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hr, he]
  rw [h1] at h
  simp at h

section Region

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 4000000 in
/-- **The region of the cut `.fast`**: from `major_is_proof__fast`, with `rulesNeverZeroH` answered `false`,
every run reaches the function's end (a return with the value of `majorIsProofH`, or a give-up). `np` is the
stack need of `prop_pw` (its frames and its callees'), at most 64 KiB as `former_sort_loop`'s. -/
theorem r_fast {k : Nat} (hk : XInfixAt MajorIsProof.code k) (n : Nat) (np : Nat) (hnp : np ≤ 65536)
    (hpw : (propPwC W np).Meets 0 (Kraken.Labels.label! "prop_pw"))
    (hK : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (hIP : (isPropC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "is_prop_type"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MIP) (R : SepProp) (ra : Int64) (t : MachineData) (φc : Nat) :
    (cuts W K n x R ra t).Region ((majorIsProofCN W K n).Outcome 0 x R ra t) (.fast φc) := by
  rw [out_eq]
  xenter hk
  obtain ⟨hsp, hdf, hkept, h12, h13, h14, h15, hbx, hbp, hS14, hB15, hal, hlo1, harea, hlo, hφn, hφt,
    hrep, hlive, hacc, hφc, hnz⟩ := hpre
  have hb := t_of_s hsp
  have ht24 : 24 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; lia
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by rw [hsp]; exact sub24_toNat ht24
  have hm32 : x.a.m < 2 ^ 32 := hlive.lt32 hrep.1.wf
  have hS : x.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : x.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  refine wpS_ent (P' := FrameS ra t s.regs.rsp.toBitVec ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗
      KnotWords x.S x.lim φc x.e ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) ?_ ?_
  · rw [frame_rel hb, ← hsp]
    exact fun _ h => h
  simp only [FrameS, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 32) (by unfold cStackSlack at hlo1; lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hneed0 : x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; lia
  have hneedM : x.lo.toNat + np + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; lia
  obtain ⟨hsr, hsw⟩ : StackAt 24 t.regs.rsp.toBitVec := harea.guard (by unfold cStackSlack at hlo1; lia)
  rw [hb] at hsr hsw
  xrun hk
  xcallK hpw with (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x.x x.σ φc (⟨x.a.m⟩ : HE)) (frame := F1)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    xent
  case h14 => exact hS.symm
  case h15 => exact hB.symm
  case hregs => exact ⟨zext32 hbx hm32, hlive⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφc hφt
  case htop => exact Nat.le_trans hφc hφt
  case hlo => exact hlo
  case hneed => exact hneedM
  case hacc => exact hacc
  case hxacc => trivial
  case hdf => exact hdf
  case harea => exact harea8
  case hal => exact hal0
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
  case hret =>
    intro s1 pw σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    have hφ1' : φ1 ≤ φc := hφ1
    have hrax1 : s1.regs.rax.toBitVec.toNat = pwCode pw := hres1
    have hle2 := pwCode_le pw
    have hG1 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x x1 := hgeo1
    have hX1 : x.σ.store.Ext σ1.store := hext1
    have hX1_pk := hext1_pk
    simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    xrun hk
    ·
      have hne1 : pwCode pw ≠ 1 := code_ne hrax1 (by assumption)
      have hne2 : pwCode pw ≠ 2 := code_ne hrax1 (by assumption)
      have hc0 : pwCode pw = 0 := by lia
      have hlive1 : LiveE σ1.store x.a.m := hlive.ext hX1
      xcallK hK.asksInfer with (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x1 σ1 φ1 (⟨x.a.m, true, x.a.d⟩ : HFD)) (frame := F2)
      case hmem =>
        simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
        xent
      case h14 => exact hS.symm
      case h15 => exact hB.symm
      case hregs => exact ⟨zext32 hbx hm32, rfl, hbp, hlive1⟩
      case hrep => exact hrep1
      case hn => exact Nat.le_trans hφ1' (Nat.le_trans hφc hφn)
      case htop => exact Nat.le_trans hφ1' (Nat.le_trans hφc hφt)
      case hlo => exact hlo
      case hneed => exact hneed0
      case hacc => exact hacc.of_geom hgeo1
      case hxacc => trivial
      case hdf => first | rfl | exact hdf
      case harea => exact harea8
      case hal => exact hal0
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
      case hret =>
        intro s2 tt σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        have hφ2' : φ2 ≤ φ1 := hφ2
        have htt : s2.regs.rax.toBitVec.toNat = tt := hres2.1
        have hltt : LiveE σ2.store tt := hres2.2
        have htt32 : tt < 2 ^ 32 := hltt.lt32 hrep2.1.wf
        have hG2 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x x2 := hG1.trans hgeo2
        have hX2 : x.σ.store.Ext σ2.store := hX1.trans hext2
        have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hext2 hX1_pk hext2_pk)
        simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
        xrun hk
        xcallK hIP with (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x2 σ2 φ2 (⟨tt, x.a.d⟩ : HD)) (frame := F3)
        case hmem =>
          simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
          xent
        case h14 => exact hS.symm
        case h15 => exact hB.symm
        case hregs => exact ⟨zext32 htt htt32, hbp, hltt⟩
        case hrep => exact hrep2
        case hn => exact Nat.le_trans hφ2' (Nat.le_trans hφ1' (Nat.le_trans hφc hφn))
        case htop => exact Nat.le_trans hφ2' (Nat.le_trans hφ1' (Nat.le_trans hφc hφt))
        case hlo => exact hlo
        case hneed => exact hneed0
        case hacc => exact hacc.of_geom hG2
        case hxacc => trivial
        case hdf => first | rfl | exact hdf
        case harea => exact harea8
        case hal => exact hal0
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
        case hret =>
          intro s3 v3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
          have hφ3' : φ3 ≤ φ2 := hφ3
          simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
          xrun hk
          xend
          refine mip_ret W K v3 σ3 x3 φ3 hb hlo1 ?_ (by first | rfl | exact hdf)
            ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept
            ⟨(mip_z hnz).trans ((tl_0 hm1 hc0 hm2).trans hm3), hres3, hrep3, hG2.trans hgeo3,
              hX2.trans hext3, by lia, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk)⟩ hm ?_
          · first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          · simp only [KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
            xent
    ·
      have hc1 : pwCode pw = 1 := code_eq hrax1 hle2 (by lia) (by assumption)
      xend
      refine mip_ret W K false σ1 x1 φ1 hb hlo1 ?_ (by first | rfl | exact hdf)
        ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept
        ⟨(mip_z hnz).trans (tl_1 hm1 hc1), rfl, hrep1, hG1, hX1, Nat.le_trans hφ1' hφc, hX1_pk⟩ hm ?_
      · first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · simp only [KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
        xent
    ·
      have hc2 : pwCode pw = 2 := code_eq hrax1 hle2 (by lia) (by assumption)
      xend
      refine mip_ret W K true σ1 x1 φ1 hb hlo1 ?_ (by first | rfl | exact hdf)
        ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept
        ⟨(mip_z hnz).trans (tl_2 hm1 hc2), rfl, hrep1, hG1, hX1, Nat.le_trans hφ1' hφc, hX1_pk⟩ hm ?_
      · first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · simp only [KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
        xent

end Region

end ConLecheX86.F2.Prove.F7.MajorIsProof
