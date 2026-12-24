import ConLecheX86.F2.Prove.F7.WhnfCore
import ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts
import ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode
import ConLecheX86.F2.Prove.F7.UnfoldDefM
import ConLecheX86.F2.Prove.F7.UnfoldWhnfM2
import ConLecheX86.F2.Prove.F7.UnfoldDefBase
import ConLecheX86.Hand.Prove.F7.ProjLazyLemmas
import ConLecheX86.Hand.Prove.F7.CvHit
import ConLecheX86.F2.Prove.F7.KCall

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.WhnfCore
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore
open_if_ns ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7.WhnfCore.R1Aux

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : Lim2)

/-- The block `whnf_core_ua__cv_k:` inside `uaPre`, after the blocks up to `whnf_core_ua__fr_k:`. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaEk.cvk_at {k : Nat}
    (hk : XInfixAt ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.uaPre k) :
    XInfixAt ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_cv_k
      (k + List.length ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_entry +
        List.length ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_sl_loop +
        List.length ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_sl_done +
        List.length ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_fr_k) := by
  have e : ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.uaPre =
      (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_entry ++ ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_sl_loop ++
        ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_sl_done ++ ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_fr_k) ++
      (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_cv_k ++ (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_buf ++
        ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_wm ++ ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_peel_l)) := by
    simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.uaPre, List.append_assoc]
  rw [e] at hk
  have h := hk.append_right.append_left
  simpa only [List.length_append, Nat.add_assoc] using h

set_option maxHeartbeats 40000000 in
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaEk.r_fr {k0 : Nat}
    (hk : XInfixAt ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.uaPre k0) (nua n : Nat)
    (hCV : (asksConstValK (KView.withEnv W)).Meets 0 (Kraken.Labels.label! "asks_const_val"))
    (hW : ConLecheX86.Hand.Prove.F7.CvHit.CvT9 W)
    (y : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (kk hd nm lsu : Nat) (cv : CValH) (av : Nat) (bv : ReducibilityHint) (φc : Nat) :
    (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.cuts W K nua n y R ra t).Region
      ((ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC (KView.withEnv W) K nua n).Outcome 0 y R ra t)
      (.fr kk hd nm lsu cv av bv φc) := by
  xenter hk
  obtain ⟨hEnt, ⟨hsp, hbp, h14, h15, hdf, hkept⟩, hbx, hr13, hr12, hnum, hfn, hvhd, hfv, hl, hφc⟩ := hpre
  have hE := hEnt
  obtain ⟨hal, ⟨hS, hB, ⟨-, -, hlive⟩, hrep, -, hφt, hslk, -⟩, ⟨hacc, -, harea⟩, hlimt⟩ := hE
  have hok := hrep.1
  have he32 : y.a.i < 2 ^ 32 := hlive.lt32 hok.wf
  have hlo : y.lo.toNat + 331776 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslk; lia
  have ht120 : 120 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hfb := R1Aux.fb_toNat ht120
  rw [pk_nil] at hsp
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 120 := by rw [hsp]; exact hfb
  have hS' : y.S = s.regs.r14.toBitVec := by rw [h14, hS]
  have hB' : y.B = s.regs.r15.toBitVec := by rw [h15, hB]
  have hSw : WrOK s.regs.r14.toBitVec 4096 := hS' ▸ hacc.1.1
  have halC : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hareaC : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 128) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 128 = s.regs.rsp.toBitVec - 8#64 by
      rw [hsp]; unfold fb; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  obtain ⟨htag, hfl, h2h, hend, hw32⟩ := live_facts2 hok hvhd
  obtain ⟨hnd, ⟨lus, hlus⟩, hn32, hus32, hpk⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewE_const2 hok hvhd
  have hu4 : (Node.e (NodeE.const nm lsu)).units = 8 := by simp [Node.units, Node.small, Node.words]
  have hd3 : hd + 3 < y.x.img.us.length := by lia
  have hd7 : hd + 7 < y.x.img.us.length := by lia
  have hz13 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r13.toBitVec)).toNat = hd :=
    ConLecheX86.F2.Prove.F7.UnfoldDef.zext32 hr13 hw32
  have h13_3 : s.regs.r13.toBitVec.toNat + 3 < y.x.img.us.length := by rw [hr13]; exact hd3
  have hB2 : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by
    rw [← hB']; exact hacc.1.2.1
  simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Mem0]
  refine wpS_sepExists (fun l => ?_)
  simp only [ConLecheX86.Prove.F7.WhnfCore.Fr, LocCells, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  rw [← hbp]
  simp only [hS', hB']
  xrun hk
  ·
    rename_i hcv
    have hw0 : ConLecheX86.F2.Prove.Kept.cvalRead y.x.img.us hd ≠ 0 := by
      rw [hz13] at hcv
      intro h0
      have h0' : y.x.img.us.getD (hd + 7) 0#32 = 0#32 :=
        BitVec.eq_of_toNat_eq (by simpa [ConLecheX86.F2.Prove.Kept.cvalRead] using h0)
      rw [h0'] at hcv
      exact absurd hcv (by decide)
    have hu_rax : (BitVec.setWidth 64 (y.x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32
        s.regs.r13.toBitVec)).toNat + 7) 0#32)).toNat = ConLecheX86.F2.Prove.Kept.cvalRead y.x.img.us hd := by
      rw [hz13, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]; rfl
    obtain ⟨hres1, hlv, -, -, -, -⟩ :=
      ConLecheX86.Hand.Prove.F7.CvHit.cvHit_model (ConLecheX86.Hand.Prove.F7.CvHit.cvT9_withEnv hW)
        (⟨y.S, y.B, y.fe, y.x, y.σ, φc, y.e, y.lo, y.lim, ⟨hd⟩⟩ :
          KArgs (KView.withEnv W) ConLecheX86.Prove.F5c.CK) hrep hvhd hw0
    have hask := askConst_hit (fe := y.fe) (ConLecheX86.Hand.Prove.F7.CvHit.cvHit_kept (ConLecheX86.Hand.Prove.F7.CvHit.cvT9_withEnv hW) hrep hvhd hw0)
    xcut (.cv kk (ConLecheX86.F2.Prove.Kept.cvalRead y.x.img.us hd) y.σ y.x φc)
    · exact ⟨hEnt, ⟨by rw [pk_nil]; exact hsp, hbp, h14, h15, by first | rfl | exact hdf,
        by first | exact hkept | exact Kept.intro⟩, hbx, hu_rax, hr12, hnum, hlive,
        fun args r σ2 ha hm2 => ConLecheX86.F2.Prove.F7.UnfoldWhnf.uf_some hfn hvhd hfv hl hask ha hm2,
        ⟨hrep, KGeom.refl _, Store.Ext.refl _, fun _ _ _ => rfl, hφc⟩, hacc, hlv⟩
    · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Mem0]
      refine sat_sepExists.2 ⟨l, ?_⟩
      simp only [ConLecheX86.Prove.F7.WhnfCore.Fr, LocCells, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rw [← hbp]
      simp only [hS', hB']
      xsep hm
    try lia
  ·
    have hcvk := ConLecheX86.Hand.Prove.F7.WhnfCoreUaEk.cvk_at hk
    rename_i hcv
    have hw0 : ConLecheX86.F2.Prove.Kept.cvalRead y.x.img.us hd = 0 := by
      rw [hz13] at hcv
      show (y.x.img.us.getD (hd + 7) 0#32).toNat = 0
      rw [hcv]; rfl
    have hnone := ConLecheX86.Hand.Prove.F7.CvHit.cvHit_none (ConLecheX86.Hand.Prove.F7.CvHit.cvT9_withEnv hW) hrep hvhd hw0
    refine ConLecheX86.F2.Prove.F7.wpS_callK (KView.withEnv W)
      (F := ConLecheX86.Prove.F7.WhnfCore.Fr ra t y.a.d false l [] ∗ R) (by xtgt) hCV
      (⟨y.S, y.B, y.fe, y.x, y.σ, φc, y.e, y.lo, y.lim, ⟨hd⟩⟩ :
        KArgs (KView.withEnv W) ConLecheX86.Prove.F5c.CK)
      ?hmem hS'.symm hB'.symm ?hregs hrep (by show φc ≤ fuelTop; lia) (by show φc ≤ fuelTop; lia) hslk
      (by show y.lo.toNat + 80 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia) hacc trivial hareaC halC
      (by first | rfl | exact hdf) ?hret ?hend
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.Prove.F7.WhnfCore.Fr, LocCells, KCells, StoreCells2, KnotWords, LimitCell,
        ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rw [show s.regs.rsp.toBitVec = pk t [] by rw [pk_nil]; exact hsp]
      rw [← hbp]
      simp only [hS', hB']
      xent
    case hregs =>
      exact ⟨hz13, nm, lsu, hvhd⟩
    case hend =>
      intro ra' a' s'' hg hm'
      refine Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg h14 h15
        (by first | exact hkept | exact Kept.intro), ?_⟩))
      rw [← sepConj_assoc] at hm'
      exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm'
    case hret =>
      intro s3 v σ1 x1 φ1 hres1 hrax1 hrep1 hgeom1 hext1 hφ1 hpk1
      have hφ1' : φ1 ≤ φc := hφ1
      refine X86WP.Loop.nil_exit (X86WP.Loop.label_head hcvk rfl) ?_
      xcut (.cv kk v σ1 x1 φ1)
      · exact ⟨hEnt, ⟨by rw [pk_nil]; exact hsp, hbp, h14, h15, by first | rfl | exact hdf,
          by first | exact hkept | exact Kept.intro⟩, hbx, hrax1.1, hr12,
          ConLecheX86.F2.Prove.F7.UnfoldDef.numArgsS_ext hext1 _ hnum, LiveE.ext hext1 hlive,
          fun args r σ2 ha hm2 => ConLecheX86.F2.Prove.F7.UnfoldWhnf.uf_some hfn hvhd hfv hl (askConst_miss hnone hres1) ha hm2,
          ⟨hrep1, hgeom1, hext1, hpk1, Nat.le_trans hφ1' hφc⟩, KAcc.of_geom hacc hgeom1, hrax1.2⟩
      · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Mem0]
        refine sat_sepExists.2 ⟨l, ?_⟩
        simp only [ConLecheX86.F2.Prove.F7.KAt] at hm
        rw [show s.regs.rsp.toBitVec = pk t [] by rw [pk_nil]; exact hsp] at hm
        xsep hm
      try lia

end ConLecheX86.F2.Prove.F7.WhnfCore
