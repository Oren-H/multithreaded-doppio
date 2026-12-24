import ConLecheX86.F2.Prove.F7.WcProjBase
import ConLecheX86.F2.Prove.F7.WcProjAux
import ConLecheX86.Hand.Prove.F7.WcKw
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.Kept.TypeGet
import ConLecheX86.Hand.Prove.F7.WcSkip

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.WhnfCore
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore

open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : WcL)

set_option maxHeartbeats 3200000 in
/-- **From `whnf_core__proj_go`** (full mode, the lookup's miss: `probeU` answered `none` at `σ1`): `wm_proj`, then
`whnf(pe, d)` and `reduce_proj`. -/
theorem proj_go {k0 : Nat} (hk : XInfixAt code k0) {N : Needs} (H : Hyp W K L N) (n : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K n) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ mf : Nat) (P : List Handle) (cur : Handle)
    (hd : y.a.d < 2 ^ 64) (f : Nat) (s : MachineData) (l : Loc)
    (hC : Com W K n f y t σ x φ P (pk t P) (ML W K L f y (mf + 1) P cur) s)
    (hbx : s.regs.rbx.toBitVec.toNat = cur) (hφm : φ ≤ mf) (sn i pe : Nat)
    (hv : σ.store.viewE? cur = some (.proj sn i pe)) (hf : y.a.f = false)
    (σ1 : RState) (x1 : KImg (KView.withEnv W)) (φ1 : Nat)
    (hm1 : probeU y.fe y.e .whnfCore cur σ = .ok (none, σ1)) (hrep1 : KRep (KView.withEnv W) y.fe x1 σ1)
    (hgeo1 : KGeom (KView.withEnv W) x x1) (hext1 : σ.store.Ext σ1.store) (hφ1' : φ1 ≤ φ)
    (hext1_pk : ConLecheX86.F2.Prove.F7.KPadsKept σ.store σ1.store x.img x1.img) :
    ExitS (fun a s' => Runs a s' ((cutsS W K L n y R ra t).Tgt ((whnfCoreC (KView.withEnv W) K n).Outcome 0 y R ra t)
        (fuelOf (Cut.proj σ x φ mf P cur) * 2 ^ 66 + rank (Cut.proj σ x φ mf P cur))))
      (Kraken.Labels.label! "whnf_core__proj_go") s
      (SepProp.Satisfies (Fr L.r ra t y.a.d y.a.f l P ∗ (KCells (KView.withEnv W) y.S y.B x1 ∗
        KnotWords y.S y.lim φ1 y.e ∗ memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R)) := by
  refine exit_runs (fun m0 hm0 => ?_)
  have hC0 := hC
  obtain ⟨h14t, h15t, hal8, harea, hslack, hlimt, hφtop, hsp, hbp, h12, h14, h15, hdf, hkept, hal, hlim, hsppk,
    hP120, hn, hyn, hφy, hpk0, hmod, hrep, hgeo, hext, hacc, hlive, hcheap⟩ := hC0
  xgoto hk hm0
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, h14t]
  have hspn : s.regs.rsp.toBitVec.toNat = (pk t P).toNat := by rw [hsp]
  have hlo16 : y.lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack; omega
  have h56 : y.S + 56#64 = s.regs.r14.toBitVec + 56#64 := by rw [hS]
  have h8 : fb t + 8#64 = s.regs.rbp.toBitVec + 8#64 := by rw [hbp]
  have hpkn := pk_toNat_r2 hP120
  have hfbn := fb_toNat (t := t) (by omega)
  have hS4 : WrOK s.regs.r14.toBitVec 4096 := hS ▸ hacc.1.1
  have hFr : WrOK s.regs.rbp.toBitVec 128 := hbp ▸ wr_in harea (by omega) (by omega)
  have hr16 : (s.regs.rsp.toBitVec - 16#64).toNat = s.regs.rsp.toBitVec.toNat - 16 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hTop : WrOK (s.regs.rsp.toBitVec - 16#64) 16 := wr_in harea (by rw [hr16]; omega) (by rw [hr16]; omega)
  have hcur : ConLecheX86.F2.Prove.F7.KeyE σ.store cur := ConLecheX86.F2.Prove.F7.KeyE.of_view hv (fun _ _ => nofun)
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, h15t]
  have hcur32 : cur < 2 ^ 32 := (Whnf.live_facts hrep.1 hcur.live).2.2.2.2
  simp only [Fr]
  rw [h8, ← hbp]
  have hok := hrep.1
  obtain ⟨hsnh, hpeh, hpel⟩ := proj_kids hok.wf hv
  have hi64 : i < 2 ^ 64 := ProjAux.proj_fit hok.wf hv
  have hpe32 : pe < 2 ^ 32 := (Whnf.live_facts hok hpel).2.2.2.2
  have hsn32 : sn < 2 ^ 32 := Nat.lt_trans hsnh hcur32
  have hb1 : KnotBelow (KView.withEnv W) K (f + 1) := hn ▸ hbelow
  have hφf : φ ≤ f := by omega
  have hdn : (BitVec.ofNat 64 y.a.d).toNat = y.a.d := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hd
  have hBacc : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hB ▸ hacc.1.2.1
  have hF : u64At x.img.us (cur + 2) = pack sn pe ∧ u64At x.img.us (cur + 6) = BitVec.ofNat 64 i :=
    fields_of hok hv
  have hu3 : x.img.us.getD (cur + 3) 0 = BitVec.ofNat 32 pe := (u64At_pack hF.1 hsn32 hpe32).2
  have h4 := node4_span hok hv rfl
  have hr8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) :=
    area_at harea (by rw [hr8]; omega) (by rw [hr8]; omega)
  have hacc1 : KAcc (KView.withEnv W) y.S y.B x1 := hacc.of_geom hgeo1
  have hc0 : BitVec.setWidth 32 (BitVec.ofNat 64 y.a.f.toNat) = 0#32 := by rw [hf]; rfl
  have hok1 := hrep1.1
  have hv1 : σ1.store.viewE? cur = some (.proj sn i pe) := hext1.viewE? hv
  have hF1 : u64At x1.img.us (cur + 2) = pack sn pe ∧
      u64At x1.img.us (cur + 6) = BitVec.ofNat 64 i := fields_of hok1 hv1
  have hu31 : x1.img.us.getD (cur + 3) 0 = BitVec.ofNat 32 pe := (u64At_pack hF1.1 hsn32 hpe32).2
  have hu21 : x1.img.us.getD (cur + 2) 0 = BitVec.ofNat 32 sn := (u64At_pack hF1.1 hsn32 hpe32).1
  have h41 := node4_span hok1 hv1 rfl
  have hBacc1 : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := hB ▸ hacc1.1.2.1
  rw [Whnf.KCells_eq, hB]
  xrun hk
  wcallK2 (H.pl f hb1) with
    (⟨y.S, y.B, y.fe, x1, σ1, φ1, y.e, y.lo, y.lim, ⟨pe, sn, i, y.a.d, 0⟩⟩ :
      KArgs (KView.withEnv W) ConLecheX86.F2.Prove.Head.PjA) (frame := FL)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, Whnf.KCells_eq]
    rw [hB, hsp]
    xent
  case h14 => exact hS.symm
  case h15 => exact hB.symm
  case hregs =>
    refine ⟨?_, ?_, ?_, ?_, ProjAux.proj_name hok1.wf hv1, hpel.ext hext1⟩
    · show (BitVec.setWidth 64 (x1.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat = pe
      rw [hbx]; exact unit_val hu31 hpe32
    · show (BitVec.setWidth 64 (x1.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = sn
      rw [hbx]; exact unit_val hu21 hsn32
    · show (u64At x1.img.us (s.regs.rbx.toBitVec.toNat + 6)).toNat = i
      rw [hbx, hF1.2, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hi64
    · exact hdn
  case hrep => exact hrep1
  case hn => show φ1 ≤ f; omega
  case htop => show φ1 ≤ fuelTop; omega
  case hlo => exact hslack
  case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hacc1
  case hxacc => trivial
  case harea => exact harea8
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' h14 h15 hkept (Whnf.end_any hm' (by xent))))
  case hret =>
    intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
    have hφ2' : φ2 ≤ φ1 := hφ2
    simp only [KAt]
    have hgeo12 : KGeom (KView.withEnv W) x x2 := hgeo1.trans hgeo2
    have hext12 : σ.store.Ext σ2.store := hext1.trans hext2
    have hext12_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)
    have hacc2 : KAcc (KView.withEnv W) y.S y.B x2 := hacc.of_geom hgeo12
    have hok2 := hrep2.1
    have hv2 : σ2.store.viewE? cur = some (.proj sn i pe) := hext12.viewE? hv
    have hF2 : u64At x2.img.us (cur + 2) = pack sn pe ∧
        u64At x2.img.us (cur + 6) = BitVec.ofNat 64 i := fields_of hok2 hv2
    have hu32 : x2.img.us.getD (cur + 3) 0 = BitVec.ofNat 32 pe := (u64At_pack hF2.1 hsn32 hpe32).2
    have h42 := node4_span hok2 hv2 rfl
    have hBacc2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := hB ▸ hacc2.1.2.1
    rw [Whnf.KCells_eq, hB]
    xrun hk
    ·
      rename_i hz2
      cases v2 with
      | none => exact (Whnf.rax_none hres2 hz2).elim
      | some f' =>
      obtain ⟨hr2, hl2⟩ := hres2
      xcut (.contk σ2 x2 φ2 mf P cur f')
      · exact ⟨f, Com.next W K hC hsp rfl h12 rfl rfl (by first | rfl | exact hdf) hkept hal hlim hsppk hP120
          (by omega) (ProjAux.proj_lazy_some hv hf hm1 hm2) hrep2 hgeo12 hext12 hext12_pk
          (fun p hp => (hlive p hp).ext hext12) hcheap, hbx, hr2, hcur.ext hext12, hl2, by omega⟩
      · show ∃ _ : Loc, _
        refine ⟨l, ?_⟩
        rw [hsp] at hm
        simp only [Fr]
        rw [← hbp, Whnf.KCells_eq, hB]
        xsep hm
      · show φ2 * 2 ^ 66 + (2 ^ 64 + 3) < φ * 2 ^ 66 + (2 ^ 65 + 2)
        omega
    ·
      rename_i hz2
      cases v2 with
      | some f' =>
        obtain ⟨hr2, hl2⟩ := hres2
        obtain ⟨h0, -, -, -, -⟩ := Whnf.live_facts hrep2.1 hl2
        exact (Whnf.rax_some hr2 h0 hz2).elim
      | none =>
      wcallK2 (hbelow f (by omega)).whnf with
        (⟨y.S, y.B, y.fe, x2, σ2, φ2, y.e, y.lo, y.lim, ⟨pe, y.a.d⟩⟩ : KArgs (KView.withEnv W) HD) (frame := F2)
      case hmem =>
        simp only [KAt, KnotWords, LimitCell, Whnf.KCells_eq]
        rw [hB, hsp]
        xent
      case h14 => exact hS.symm
      case h15 => exact hB.symm
      case hregs =>
        refine ⟨?_, ?_, hpel.ext hext12⟩
        · show (BitVec.setWidth 64 (x2.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat = pe
          rw [hbx]; exact unit_val hu32 hpe32
        · exact hdn
      case hrep => exact hrep2
      case hn => show φ2 ≤ f; omega
      case htop => show φ2 ≤ fuelTop; omega
      case hlo => exact hslack
      case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
      case hacc => exact hacc2
      case hxacc => trivial
      case harea => exact harea8
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (rmC.out_end_of _ hg' h14 h15 hkept (Whnf.end_any hm' (by xent))))
      case hret =>
        intro s3 c3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        obtain ⟨hr3, hl3⟩ := hres3
        have hφ3' : φ3 ≤ φ2 := hφ3
        have hc232 : c3 < 2 ^ 32 := (Whnf.live_facts hrep3.1 hl3).2.2.2.2
        simp only [KAt]
        have hgeo13 : KGeom (KView.withEnv W) x x3 := hgeo12.trans hgeo3
        have hext13 : σ.store.Ext σ3.store := hext12.trans hext3
        have hext13_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext12 hext3 hext12_pk hext3_pk)
        have hacc3 : KAcc (KView.withEnv W) y.S y.B x3 := hacc.of_geom hgeo13
        have hok3 := hrep3.1
        have hv3 : σ3.store.viewE? cur = some (.proj sn i pe) := hext13.viewE? hv
        have hF3 : u64At x3.img.us (cur + 2) = pack sn pe ∧
            u64At x3.img.us (cur + 6) = BitVec.ofNat 64 i := fields_of hok3 hv3
        have hu23 : x3.img.us.getD (cur + 2) 0 = BitVec.ofNat 32 sn := (u64At_pack hF3.1 hsn32 hpe32).1
        have h43 := node4_span hok3 hv3 rfl
        have hBacc3 : RdOK s.regs.r15.toBitVec (4 * x3.img.us.length) := hB ▸ hacc3.1.2.1
        rw [Whnf.KCells_eq, hB]
        xrun hk
        wcallK2 (H.rp f hb1) with
          (⟨y.S, y.B, y.fe, x3, σ3, φ3, y.e, y.lo, y.lim, ⟨sn, i, c3, y.a.d⟩⟩ : KArgs (KView.withEnv W) RP)
          (frame := F3)
        case hmem =>
          simp only [KAt, KnotWords, LimitCell, Whnf.KCells_eq]
          rw [hB, hsp]
          xent
        case h14 => exact hS.symm
        case h15 => exact hB.symm
        case hregs =>
          refine ⟨?_, ?_, ?_, ?_, ProjAux.proj_name hok3.wf hv3, hl3⟩
          · show (BitVec.setWidth 64 (x3.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = sn
            rw [hbx]; exact unit_val hu23 hsn32
          · show (u64At x3.img.us (s.regs.rbx.toBitVec.toNat + 6)).toNat = i
            rw [hbx, hF3.2, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hi64
          · exact Whnf.zext32 hr3 hc232
          · exact hdn
        case hrep => exact hrep3
        case hn => show φ3 ≤ f; omega
        case htop => show φ3 ≤ fuelTop; omega
        case hlo => exact hslack
        case hneed =>
          show y.lo.toNat + N.nr + 8 ≤ s.regs.rsp.toBitVec.toNat
          have := H.hnr; unfold cStackSlack at hslack this; omega
        case hacc => exact hacc3
        case hxacc => trivial
        case harea => exact harea8
        case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (rmC.out_end_of _ hg' h14 h15 hkept (Whnf.end_any hm' (by xent))))
        case hret =>
          intro s4 v4 σ4 x4 φ4 hm4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
          have hφ4' : φ4 ≤ φ3 := hφ4
          simp only [KAt]
          xrun hk
          ·
            rename_i hz4
            cases v4 with
            | none => exact (Whnf.rax_none hres4 hz4).elim
            | some m' =>
            obtain ⟨hr4, hl4⟩ := hres4
            have hext4' : σ.store.Ext σ4.store := hext13.trans hext4
            have hext4'_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext13 hext4 hext13_pk hext4_pk)
            xcut (.contk σ4 x4 φ4 mf P cur m')
            · exact ⟨f, Com.next W K hC hsp rfl h12 rfl rfl (by first | rfl | exact hdf) hkept hal hlim hsppk hP120
                (by omega) (ProjAux.proj_full_some hv hf hm1 hm2 hm3 hm4) hrep4 (hgeo13.trans hgeo4) hext4' hext4'_pk
                (fun p hp => (hlive p hp).ext hext4') hcheap, hbx, hr4, hcur.ext hext4', hl4, by omega⟩
            · show ∃ _ : Loc, _
              refine ⟨l, ?_⟩
              rw [hsp] at hm
              simp only [Fr]
              rw [← hbp]
              xsep hm
            · show φ4 * 2 ^ 66 + (2 ^ 64 + 3) < φ * 2 ^ 66 + (2 ^ 65 + 2)
              omega
          ·
            rename_i hz4 _
            cases v4 with
            | some m' =>
              obtain ⟨hr4, hl4⟩ := hres4
              obtain ⟨h0, -, -, -, -⟩ := Whnf.live_facts hrep4.1 hl4
              exact (Whnf.rax_some hr4 h0 hz4).elim
            | none =>
            have hext4' : σ.store.Ext σ4.store := hext13.trans hext4
            have hext4'_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext13 hext4 hext13_pk hext4_pk)
            xcut (.donep σ4 x4 φ4 P cur cur)
            · exact ⟨f, Com.next W K hC hsp rfl h12 rfl rfl (by first | rfl | exact hdf) hkept hal hlim hsppk hP120
                (by omega) (ProjAux.proj_full_none hv hf hm1 hm2 hm3 hm4) hrep4 (hgeo13.trans hgeo4) hext4' hext4'_pk
                (fun p hp => (hlive p hp).ext hext4') hcheap, hbx, Whnf.zext32 hbx hcur32, hcur.ext hext4',
                hcur.ext hext4', hf⟩
            · show ∃ _ : Loc, _
              refine ⟨l, ?_⟩
              rw [hsp] at hm
              simp only [Fr]
              rw [← hbp]
              xsep hm
            · show φ4 * 2 ^ 66 + (2 ^ 64 + 1) < φ * 2 ^ 66 + (2 ^ 65 + 2)
              omega

end ConLecheX86.F2.Prove.F7.WhnfCore
