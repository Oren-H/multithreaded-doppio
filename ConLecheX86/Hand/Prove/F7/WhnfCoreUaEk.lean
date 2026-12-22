import ConLecheX86.F2.Prove.F7.WhnfCore
import ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts
import ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode
import ConLecheX86.F2.Prove.F7.UnfoldDefM
import ConLecheX86.F2.Prove.F7.UnfoldDefBase
import ConLecheX86.Hand.Prove.F7.ProjLazyLemmas
import ConLecheX86.Hand.Prove.F7.CvHit
import ConLecheX86.F2.Prove.F7.KCall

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

/-- The block `whnf_core_ua__cv_k:` inside `uaPre`, after the blocks up to `whnf_core_ua__ef_k:`. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaEk.cvk_at {k : Nat}
    (hk : XInfixAt ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.uaPre k) :
    XInfixAt ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_cv_k
      (k + List.length ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_entry +
        List.length ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_sl_loop +
        List.length ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_sl_done +
        List.length ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_ef_k) := by
  have e : ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.uaPre =
      (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_entry ++ ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_sl_loop ++
        ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_sl_done ++ ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_ef_k) ++
      (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_cv_k ++ (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_buf ++
        ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_wm ++ ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_mk)) := by
    simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.uaPre, List.append_assoc]
  rw [e] at hk
  have h := hk.append_right.append_left
  simpa only [List.length_append, Nat.add_assoc] using h

set_option maxHeartbeats 40000000 in
/-- **The region of `.ek`**: to `.none` (not a definition, or the level counts differ), or to `.cv` (the
cached value, or `const_val_at`'s answer), or a give-up inside `const_val_at`. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaEk.r_ek {k0 : Nat}
    (hk : XInfixAt ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.uaPre k0) (nua n : Nat)
    (hCV : (ConLecheX86.F2.Prove.F5c.constValAtK (KView.withEnv W)).Meets 0 (Kraken.Labels.label! "const_val_at"))
    (hW : ConLecheX86.Hand.Prove.F7.CvHit.CvT9 W)
    (y : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (kk hd nm lsu : Nat) (c : CInfoH) (φc : Nat) :
    (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.cuts W K L nua n y R ra t).Region
      ((ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC (KView.withEnv W) K nua n).Outcome 0 y R ra t)
      (.ek kk hd nm lsu c φc) := by
  xenter hk
  obtain ⟨hEnt, ⟨hsp, hbp, h14, h15, hdf, hkept⟩, hbx, hr13, hr12, hnum, hfn, hvhd, hfv, hans, hφc⟩ := hpre
  have hE := hEnt
  obtain ⟨hal, ⟨hS, hB, ⟨-, -, hlive⟩, hrep, -, hφt, hslk, -⟩, ⟨hacc, -, harea⟩, hlimt⟩ := hE
  have hok := hrep.1
  have he32 : y.a.i < 2 ^ 32 := hlive.lt32 hok.wf
  have hlo : y.lo.toNat + 1048576 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslk; omega
  have ht120 : 120 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hfb := R1Aux.fb_toNat ht120
  rw [pk_nil] at hsp
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 120 := by rw [hsp]; exact hfb
  have hS' : y.S = s.regs.r14.toBitVec := by rw [h14, hS]
  have hB' : y.B = s.regs.r15.toBitVec := by rw [h15, hB]
  have hSw : WrOK s.regs.r14.toBitVec 4096 := hS' ▸ hacc.1.1
  have halC : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hareaC : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 128) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 128 = s.regs.rsp.toBitVec - 8#64 by
      rw [hsp]; unfold fb; bv_omega] at this
  obtain ⟨htag, hfl, h2h, hend, hw32⟩ := live_facts2 hok hvhd
  obtain ⟨hnd, ⟨lus, hlus⟩, hn32, hus32, hpk⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewE_const2 hok hvhd
  have hu4 : (Node.e (NodeE.const nm lsu)).units = 8 := by simp [Node.units, Node.small, Node.words]
  have hd3 : hd + 3 < y.x.img.us.length := by omega
  have hd7 : hd + 7 < y.x.img.us.length := by omega
  have hz13 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r13.toBitVec)).toNat = hd :=
    ConLecheX86.F2.Prove.F7.UnfoldDef.zext32 hr13 hw32
  have henv : ConLecheX86.F2.Prove.Env.EnvRep y.σ.store y.fe y.x.img y.x.env := hrep.2.2.1.rep
  obtain ⟨base, ws, lim, o, ob, Rest, hraxv, hob, hrdxv, hcr, hlim, hb64, hrd, hcells⟩ :=
    ConLecheX86.Hand.Prove.F7.ProjLazy.UW.crec_split2 y.S henv hacc.2.2.1 hans
  have ho6 : o + 6 ≤ lim := hcr.1
  have hows : o + 6 ≤ ws.length := by omega
  have hidx0 : (ob * 8#64).toNat / 8 = o := by
    rw [BitVec.toNat_mul, hob, BitVec.toNat_ofNat]; omega
  have hidxo : (ob * 8#64).toNat / 8 < ws.length := by rw [hidx0]; omega
  refine ConLecheX86.F2.Prove.F7.UnfoldDef.wpS_rax_rdx hraxv hrdxv ?_
  simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Mem0]
  refine wpS_sepExists (fun l => ?_)
  simp only [Fr, LocCells, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  rw [show (KView.withEnv W).envCells y.S y.B y.x.env = ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl, hcells]
  rw [← hbp]
  simp only [hS', hB']
  xrun hk
  ·
    have hkne : (BitVec.setWidth 8 (ws.getD ((ob * 8#64).toNat / 8) 0#64) == 2#8) = false := by
      assumption
    have hck : ConLecheX86.Prove.Env.ckOf c ≠ 2 :=
      ConLecheX86.F2.Prove.F7.UnfoldDef.ck_ne hob (by omega) hcr hkne (by decide)
    xcut (.none y.σ y.x φc)
    · refine ⟨hEnt, ⟨by rw [pk_nil]; exact hsp, hbp, h14, h15, by first | rfl | exact hdf,
        by first | exact hkept | exact Kept.intro⟩,
        ConLecheX86.F2.Prove.F7.UnfoldDef.ud_nodefn hfn hvhd ?_,
        ⟨hrep, KGeom.refl _, Store.Ext.refl _, fun _ _ _ => rfl, hφc⟩, hacc⟩
      intro cv a b hc
      rw [hfv] at hc
      have hcd : c = .defnInfo cv a b := by injection hc
      exact absurd (ConLecheX86.Prove.Env.ckOf_eq_defn.mpr ⟨cv, a, b, hcd⟩) hck
    · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Mem0]
      refine sat_sepExists.2 ⟨l, ?_⟩
      simp only [Fr, LocCells, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rw [show (KView.withEnv W).envCells y.S y.B y.x.env = ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl,
        hcells]
      rw [← hbp]
      simp only [hS', hB']
      xsep hm
  ·
    have hk2 : BitVec.setWidth 8 (ws.getD ((ob * 8#64).toNat / 8) 0#64) = 2#8 := by assumption
    have hck : ConLecheX86.Prove.Env.ckOf c = 2 :=
      ConLecheX86.F2.Prove.F7.UnfoldDef.ck_eq (k := 2) hob (by omega) hcr hk2 (by decide)
    obtain ⟨cv, av, bv, rfl⟩ := ConLecheX86.Prove.Env.ckOf_eq_defn.mp hck
    have hplist : ConLecheX86.Prove.Env.ListAt ws lim (Prove.Store.fld (ws.getD (o + 1) 0) 32 32) cv.lps :=
      hcr.2.2.1
    have hpv : (BitVec.setWidth 64 (BitVec.setWidth 32
        (ws.getD (ob.toNat + 1) 0#64 >>> 32))).toNat = Prove.Store.fld (ws.getD (o + 1) 0) 32 32 := by
      rw [hob]; exact ConLecheX86.F2.Prove.F7.UnfoldDef.hi32_fld _
    have hple := hplist.1
    have hidxp : (BitVec.setWidth 64 (BitVec.setWidth 32
        (ws.getD (ob.toNat + 1) 0#64 >>> 32)) * 8#64).toNat / 8 < ws.length := by
      rw [ConLecheX86.Prove.F5.Spine.idx0 hpv (ConLecheX86.F2.Prove.F7.UnfoldDef.fld_lt32 _ _)]
      exact ConLecheX86.F2.Prove.F7.UnfoldDef.lt_of_listAt hple hlim
    have hidxc1 : (ob * 8#64 + 12#64).toNat / 8 = o + 1 := ConLecheX86.F2.Prove.F7.UnfoldDef.idx12 hob (by omega)
    have hidxc1b : (ob * 8#64 + 12#64).toNat / 8 < ws.length := by rw [hidxc1]; omega
    have hXlt : (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 1) 0#64 >>> 32))).toNat < 2 ^ 32 := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]; omega
    have hrdl : RdOK (base + BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 1) 0#64 >>> 32)) * 8#64) 4 := by
      refine hrd.within ?_
      rw [show base + BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 1) 0#64 >>> 32)) * 8#64 - base
        = BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 1) 0#64 >>> 32)) * 8#64 by bv_omega]
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat] at hidxp ⊢
      omega
    have h13_3 : s.regs.r13.toBitVec.toNat + 3 < y.x.img.us.length := by rw [hr13]; exact hd3
    have hB2 : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by
      rw [← hB']; exact RdOK.of_wr hacc.1.2.1
    have hcxu : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.r13.toBitVec.toNat + 3) 0#32)).toNat = lsu := by
      rw [hr13]
      exact ConLecheX86.Hand.Prove.F7.ProjLazy.UW.zext_unit
        (ConLecheX86.Hand.Prove.F7.ProjLazy.UW.unit_hi_pack hpk hn32 hus32)
    obtain ⟨hlw, hlsN, hlu4⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewLs_len2 hok hlus
    have hlsb : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.r13.toBitVec.toNat + 3) 0#32)).toNat + 8 / 4 + 1 <
        y.x.img.us.length := by
      rw [hcxu]; exact ConLecheX86.Hand.Prove.F7.ProjLazy.UW.lsb_of hlsN hlu4
    have hlusb : lus.length < 2 ^ 64 :=
      ConLecheX86.F2.Prove.F7.UnfoldDef.lt64_of_lt33 (ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewLs_len_lt2 hok hlus)
    have hlpsb : cv.lps.length < 2 ^ 64 := ConLecheX86.F2.Prove.F7.UnfoldDef.lps_lt hple hlim hb64
    have hlpsv : (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (BitVec.toNat
        (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 1) 0#64 >>> 32)) * 8#64)
          / 8) 0#64))).toNat = cv.lps.length := by
      rw [ConLecheX86.Prove.F5.Spine.idx0 hpv (ConLecheX86.F2.Prove.F7.UnfoldDef.fld_lt32 _ _),
        ConLecheX86.F2.Prove.F7.UnfoldDef.lo32_fld]
      exact hplist.2.1
    have harena : u64At y.x.img.us ((BitVec.setWidth 64 (y.x.img.us.getD
        (s.regs.r13.toBitVec.toNat + 3) 0#32)).toNat + 2) = BitVec.ofNat 64 lus.length := by
      rw [hcxu]; exact hlw
    have hlsl : y.σ.store.lsLen? lsu = some lus.length := by
      simp only [Store.lsLen?, hlus, Option.map_some]
    xstep
    ·
      rename_i hcmp
      have hne : lus.length ≠ cv.lps.length :=
        ConLecheX86.F2.Prove.F7.UnfoldDef.len_ne harena hlpsv hlusb hlpsb hcmp
      xcut (.none y.σ y.x φc)
      · exact ⟨hEnt, ⟨by rw [pk_nil]; exact hsp, hbp, h14, h15, by first | rfl | exact hdf,
          by first | exact hkept | exact Kept.intro⟩,
          ConLecheX86.F2.Prove.F7.UnfoldDef.ud_lps hfn hvhd hfv hlsl hne,
          ⟨hrep, KGeom.refl _, Store.Ext.refl _, fun _ _ _ => rfl, hφc⟩, hacc⟩
      · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Mem0]
        refine sat_sepExists.2 ⟨l, ?_⟩
        simp only [Fr, LocCells, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
        rw [show (KView.withEnv W).envCells y.S y.B y.x.env = ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl,
          hcells]
        rw [← hbp]
        simp only [hS', hB']
        xsep hm
      try omega
    ·
      rename_i heqc _ hcv
      have heq : lus.length = cv.lps.length :=
        ConLecheX86.F2.Prove.F7.UnfoldDef.len_eq harena hlpsv hlusb hlpsb (beq_iff_eq.mpr heqc)
      have hl : y.σ.store.lsLen? lsu = some cv.lps.length := by rw [hlsl, heq]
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
      xcut (.cv kk (ConLecheX86.F2.Prove.Kept.cvalRead y.x.img.us hd) y.σ y.x φc)
      · exact ⟨hEnt, ⟨by rw [pk_nil]; exact hsp, hbp, h14, h15, by first | rfl | exact hdf,
          by first | exact hkept | exact Kept.intro⟩, hbx, hu_rax, hr12, hnum, hlive,
          fun args r σ2 ha hm2 => ConLecheX86.F2.Prove.F7.UnfoldDef.ud_ok hfn hvhd hfv hl hres1 ha hm2,
          ⟨hrep, KGeom.refl _, Store.Ext.refl _, fun _ _ _ => rfl, hφc⟩, hacc, hlv⟩
      · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Mem0]
        refine sat_sepExists.2 ⟨l, ?_⟩
        simp only [Fr, LocCells, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
        rw [show (KView.withEnv W).envCells y.S y.B y.x.env = ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl,
          hcells]
        rw [← hbp]
        simp only [hS', hB']
        xsep hm
      try omega
    ·
      rename_i heqc _ _
      have heq : lus.length = cv.lps.length :=
        ConLecheX86.F2.Prove.F7.UnfoldDef.len_eq harena hlpsv hlusb hlpsb (beq_iff_eq.mpr heqc)
      have hl : y.σ.store.lsLen? lsu = some cv.lps.length := by rw [hlsl, heq]
      have hcvk := ConLecheX86.Hand.Prove.F7.WhnfCoreUaEk.cvk_at hk
      refine ConLecheX86.F2.Prove.F7.wpS_callK (KView.withEnv W)
        (F := Fr ra t y.a.d false l [] ∗ R) (by xtgt) hCV
        (⟨y.S, y.B, y.fe, y.x, y.σ, φc, y.e, y.lo, y.lim, ⟨hd⟩⟩ :
          KArgs (KView.withEnv W) ConLecheX86.Prove.F5c.CK)
        ?hmem hS'.symm hB'.symm ?hregs hrep (by show φc ≤ fuelTop; omega) (by show φc ≤ fuelTop; omega) hslk
        (by show y.lo.toNat + 80 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega) hacc trivial hareaC halC
        (by first | rfl | exact hdf) ?hret ?hend
      case hmem =>
        simp only [ConLecheX86.F2.Prove.F7.KAt, Fr, LocCells, KCells, StoreCells2, KnotWords, LimitCell,
          ConLecheX86.Prove.F7.FuelCell, TowerCell]
        rw [show (KView.withEnv W).envCells y.S y.B y.x.env = ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl,
          hcells]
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
            fun args r σ2 ha hm2 => ConLecheX86.F2.Prove.F7.UnfoldDef.ud_ok hfn hvhd hfv hl hres1 ha hm2,
            ⟨hrep1, hgeom1, hext1, hpk1, Nat.le_trans hφ1' hφc⟩, KAcc.of_geom hacc hgeom1, hrax1.2⟩
        · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Mem0]
          refine sat_sepExists.2 ⟨l, ?_⟩
          simp only [ConLecheX86.F2.Prove.F7.KAt] at hm
          rw [show s.regs.rsp.toBitVec = pk t [] by rw [pk_nil]; exact hsp] at hm
          xsep hm
        try omega

end ConLecheX86.F2.Prove.F7.WhnfCore
