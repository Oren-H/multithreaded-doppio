import ConLecheX86.F2.Prove.F7.WcProjAux
import ConLecheX86.Hand.Prove.F7.WcKw
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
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
      (SepProp.Satisfies (Fr ra t y.a.d y.a.f l P ∗ (KCells (KView.withEnv W) y.S y.B x1 ∗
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
  have hcur : LiveE σ.store cur := by simp [LiveE, hv]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, h15t]
  have hcur32 : cur < 2 ^ 32 := (Whnf.live_facts hrep.1 hcur).2.2.2.2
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
  have hBacc : WrOK s.regs.r15.toBitVec (4 * x.img.us.length) := hB ▸ hacc.1.2.1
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
  have hBacc1 : WrOK s.regs.r15.toBitVec (4 * x1.img.us.length) := hB ▸ hacc1.1.2.1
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
    have hBacc2 : WrOK s.regs.r15.toBitVec (4 * x2.img.us.length) := hB ▸ hacc2.1.2.1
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
        have hBacc3 : WrOK s.regs.r15.toBitVec (4 * x3.img.us.length) := hB ▸ hacc3.1.2.1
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

set_option maxHeartbeats 3200000 in
/-- **The call at `whnf_core__proj_kw_call`** (an eager tower, or a plain miss inside a phase): `kr_wcore_get` on
`cur`; a hit goes to the finish, a miss on at `whnf_core__proj_go` (`proj_go`). -/
theorem proj_kwc {k0 : Nat} (hk : XInfixAt code k0) {N : Needs} (H : Hyp W K L N) (n : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K n) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ mf : Nat) (P : List Handle) (cur : Handle)
    (hd : y.a.d < 2 ^ 64) (f : Nat) (s : MachineData) (l : Loc)
    (hC : Com W K n f y t σ x φ P (pk t P) (ML W K L f y (mf + 1) P cur) s)
    (hbx : s.regs.rbx.toBitVec.toNat = cur) (hφm : φ ≤ mf) (sn i pe : Nat)
    (hv : σ.store.viewE? cur = some (.proj sn i pe)) (hf : y.a.f = false)
    (hdi : s.regs.rdi.toBitVec.toNat = cur) :
    ExitS (fun a s' => Runs a s' ((cutsS W K L n y R ra t).Tgt ((whnfCoreC (KView.withEnv W) K n).Outcome 0 y R ra t)
        (fuelOf (Cut.proj σ x φ mf P cur) * 2 ^ 66 + rank (Cut.proj σ x φ mf P cur))))
      (Kraken.Labels.label! "whnf_core__proj_kw_call") s
      (SepProp.Satisfies (Fr ra t y.a.d y.a.f l P ∗ (KCells (KView.withEnv W) y.S y.B x ∗
        KnotWords y.S y.lim φ y.e ∗ memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R)) := by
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
  have hcur : LiveE σ.store cur := by simp [LiveE, hv]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, h15t]
  have hcur32 : cur < 2 ^ 32 := (Whnf.live_facts hrep.1 hcur).2.2.2.2
  simp only [Fr, KnotWords, LimitCell]
  rw [h56, h8, ← hbp]
  have hok := hrep.1
  obtain ⟨hsnh, hpeh, hpel⟩ := proj_kids hok.wf hv
  have hi64 : i < 2 ^ 64 := ProjAux.proj_fit hok.wf hv
  have hpe32 : pe < 2 ^ 32 := (Whnf.live_facts hok hpel).2.2.2.2
  have hsn32 : sn < 2 ^ 32 := Nat.lt_trans hsnh hcur32
  have hb1 : KnotBelow (KView.withEnv W) K (f + 1) := hn ▸ hbelow
  have hφf : φ ≤ f := by omega
  have hdn : (BitVec.ofNat 64 y.a.d).toNat = y.a.d := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hd
  have hBacc : WrOK s.regs.r15.toBitVec (4 * x.img.us.length) := hB ▸ hacc.1.2.1
  have hF : u64At x.img.us (cur + 2) = pack sn pe ∧ u64At x.img.us (cur + 6) = BitVec.ofNat 64 i :=
    fields_of hok hv
  have hu3 : x.img.us.getD (cur + 3) 0 = BitVec.ofNat 32 pe := (u64At_pack hF.1 hsn32 hpe32).2
  have h4 := node4_span hok hv rfl
  have hr8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) :=
    area_at harea (by rw [hr8]; omega) (by rw [hr8]; omega)
  try xrun hk
  wcallK2 H.get with (⟨y.S, y.B, y.fe, x, σ, φ, y.e, y.lo, y.lim, cur⟩ : KArgs (KView.withEnv W) Handle)
    (frame := F0)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell]
    rw [h56, hsp]
    xent
  case h14 => exact hS.symm
  case h15 => exact hB.symm
  case hregs => exact ⟨hdi, hcur⟩
  case hrep => exact hrep
  case hn => show φ ≤ fuelTop; omega
  case htop => show φ ≤ fuelTop; omega
  case hlo => exact hslack
  case hneed =>
    show y.lo.toNat + N.ng + 8 ≤ s.regs.rsp.toBitVec.toNat
    have := H.hng; unfold cStackSlack at hslack this; omega
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea8
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' h14 h15 hkept (Whnf.end_any hm' (by xent))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    have hφ1' : φ1 ≤ φ := hφ1
    simp only [KAt]
    have hacc1 : KAcc (KView.withEnv W) y.S y.B x1 := hacc.of_geom hgeo1
    xrun hk stops ["whnf_core__proj_go"]
    ·
      show ExitS _ (Kraken.Labels.label! "whnf_core__proj_go") _ _
      rename_i hz
      cases v1 with
      | some r1 =>
        obtain ⟨hr1, hl1⟩ := hres1
        obtain ⟨hr0, -, -, -, hr132⟩ := Whnf.live_facts hrep1.1 hl1
        exact absurd (Whnf.low32_eq0 hr1 hr132 hz) hr0
      | none =>
      refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq ?_ (proj_go W K L hk H n hbelow y R ra t σ x φ mf P cur hd f _ l ?_ ?_ hφm sn i pe hv hf
        σ1 x1 φ1 hm1 hrep1 hgeo1 hext1 hφ1' hext1_pk)
      · intro m1 hm1x
        refine SepProp.Satisfies.mono ?_ hm1x
        simp only [Fr, KnotWords, LimitCell, hsp]
        rw [h56, h8, ← hbp]
        xent
      · exact Com.next W K hC hsp rfl h12 rfl rfl (by first | rfl | exact hdf) hkept hal hlim hsppk hP120 (Nat.le_refl _) rfl hrep
          (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl) hlive hcheap
      · exact hbx
    ·
      rename_i hz
      cases v1 with
      | none => exact absurd (Whnf.low32_ne0 hres1 hz) id
      | some r1 =>
      obtain ⟨hr1, hl1⟩ := hres1
      have hr132 : r1 < 2 ^ 32 := (Whnf.live_facts hrep1.1 hl1).2.2.2.2
      xcut (.finish σ1 x1 φ1 P r1)
      · exact ⟨f, Com.next W K hC hsp rfl h12 rfl rfl (by first | rfl | exact hdf) hkept hal hlim hsppk hP120 hφ1'
          (ProjAux.proj_hit hv hf hm1) hrep1 hgeo1 hext1 hext1_pk (fun p hp => (hlive p hp).ext hext1) hcheap,
          Whnf.zext32 hr1 hr132, hl1⟩
      · show ∃ _ : Loc, _
        refine ⟨l, ?_⟩
        rw [hsp] at hm
        simp only [Fr]
        rw [← hbp]
        xsep hm
      · show φ1 * 2 ^ 66 + 2 ^ 64 < φ * 2 ^ 66 + (2 ^ 65 + 2)
        omega

set_option maxHeartbeats 3200000 in
/-- **The hit head `whnf_core__proj_kw_hit`** of the inline arms: `rax` holds the memo's answer `r` of the plain
probe (`probeU` at `cur`, the state unchanged); `r13 = r` and the finish. -/
theorem proj_kwh {k0 : Nat} (hk : XInfixAt code k0) {N : Needs} (H : Hyp W K L N) (n : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K n) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ mf : Nat) (P : List Handle) (cur : Handle)
    (hd : y.a.d < 2 ^ 64) (f : Nat) (s : MachineData) (l : Loc)
    (hC : Com W K n f y t σ x φ P (pk t P) (ML W K L f y (mf + 1) P cur) s)
    (hbx : s.regs.rbx.toBitVec.toNat = cur) (hφm : φ ≤ mf) (sn i pe : Nat)
    (hv : σ.store.viewE? cur = some (.proj sn i pe)) (hf : y.a.f = false)
    (r : Handle) (hr : s.regs.rax.toBitVec.toNat = r)
    (hpr : probeU y.fe y.e .whnfCore cur σ = .ok (some r, σ)) (hl : LiveE σ.store r) :
    ExitS (fun a s' => Runs a s' ((cutsS W K L n y R ra t).Tgt ((whnfCoreC (KView.withEnv W) K n).Outcome 0 y R ra t)
        (fuelOf (Cut.proj σ x φ mf P cur) * 2 ^ 66 + rank (Cut.proj σ x φ mf P cur))))
      (Kraken.Labels.label! "whnf_core__proj_kw_hit") s
      (SepProp.Satisfies (Fr ra t y.a.d y.a.f l P ∗ (KCells (KView.withEnv W) y.S y.B x ∗
        KnotWords y.S y.lim φ y.e ∗ memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R)) := by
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
  have hcur : LiveE σ.store cur := by simp [LiveE, hv]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, h15t]
  have hcur32 : cur < 2 ^ 32 := (Whnf.live_facts hrep.1 hcur).2.2.2.2
  simp only [Fr, KnotWords, LimitCell]
  rw [h56, h8, ← hbp]
  have hok := hrep.1
  obtain ⟨hsnh, hpeh, hpel⟩ := proj_kids hok.wf hv
  have hi64 : i < 2 ^ 64 := ProjAux.proj_fit hok.wf hv
  have hpe32 : pe < 2 ^ 32 := (Whnf.live_facts hok hpel).2.2.2.2
  have hsn32 : sn < 2 ^ 32 := Nat.lt_trans hsnh hcur32
  have hb1 : KnotBelow (KView.withEnv W) K (f + 1) := hn ▸ hbelow
  have hφf : φ ≤ f := by omega
  have hdn : (BitVec.ofNat 64 y.a.d).toNat = y.a.d := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hd
  have hBacc : WrOK s.regs.r15.toBitVec (4 * x.img.us.length) := hB ▸ hacc.1.2.1
  have hF : u64At x.img.us (cur + 2) = pack sn pe ∧ u64At x.img.us (cur + 6) = BitVec.ofNat 64 i :=
    fields_of hok hv
  have hu3 : x.img.us.getD (cur + 3) 0 = BitVec.ofNat 32 pe := (u64At_pack hF.1 hsn32 hpe32).2
  have h4 := node4_span hok hv rfl
  have hr8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) :=
    area_at harea (by rw [hr8]; omega) (by rw [hr8]; omega)
  have hr32 : r < 2 ^ 32 := (Whnf.live_facts hrep.1 hl).2.2.2.2
  xrun hk
  xcut (.finish σ x φ P r)
  · exact ⟨f, Com.next W K hC hsp rfl h12 rfl rfl (by first | rfl | exact hdf) hkept hal hlim hsppk hP120
      (Nat.le_refl _) (ProjAux.proj_hit hv hf hpr) hrep (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl)
      hlive hcheap, Whnf.zext32 hr hr32, hl⟩
  · show ∃ _ : Loc, _
    refine ⟨l, ?_⟩
    simp only [Fr, KnotWords, LimitCell]
    rw [h56, h8, ← hbp]
    xsep hm
  · show φ * 2 ^ 66 + 2 ^ 64 < φ * 2 ^ 66 + (2 ^ 65 + 2)
    omega

/-- The region's memory at the inline arms, as `kr_wcore_get`'s cells of the knot view's ghost and a frame
(`WcT2`'s equation, with the frame's words and the stack area as the rest). -/
theorem kw_memP {S B : BitVec 64} {x : KImg (KView.withEnv W)} {lim : BitVec 64} {φ : Nat} {F M R Fr2 : SepProp}
    {a : ConLecheX86.F2.Prove.Kept.WcoreGet.Args}
    (heq : (KCells (KView.withEnv W) S B x ∗ KnotWords S lim φ false ∗ (F ∗ M ∗ R)) =
      (ConLecheX86.F2.Prove.Kept.WcoreGet.Cells S B a ∗ Fr2)) :
    (F ∗ (KCells (KView.withEnv W) S B x ∗ KnotWords S lim φ false ∗ M) ∗ R) =
      (ConLecheX86.F2.Prove.Kept.WcoreGet.Cells S B a ∗ Fr2) := by
  rw [← heq]; ac_rfl

set_option maxHeartbeats 3200000 in
/-- **The miss head `whnf_core__proj_kw_miss`** of the inline arms, over the ghost `a` of `WcT2` (plain read `0`):
outside a phase on to `whnf_core__proj_go` with the model's probe answering `none` (`proj_go`), inside one the call
(`proj_kwc`). -/
theorem proj_kwm {k0 : Nat} (hk : XInfixAt code k0) {N : Needs} (H : Hyp W K L N) (n : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K n) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ mf : Nat) (P : List Handle) (cur : Handle)
    (hd : y.a.d < 2 ^ 64) (f : Nat) (s : MachineData) (l : Loc)
    (hC : Com W K n f y t σ x φ P (pk t P) (ML W K L f y (mf + 1) P cur) s)
    (hbx : s.regs.rbx.toBitVec.toNat = cur) (hφm : φ ≤ mf) (sn i pe : Nat)
    (hv : σ.store.viewE? cur = some (.proj sn i pe)) (hf : y.a.f = false)
    (hdi : s.regs.rdi.toBitVec.toNat = cur) (he : y.e = false)
    (a : ConLecheX86.F2.Prove.Kept.WcoreGet.Args) (Fr2 : SepProp)
    (heq : (KCells (KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ false ∗
      (Fr ra t y.a.d y.a.f l P ∗ memRegion y.lo ((pk t P).toNat - y.lo.toNat) ∗ R)) =
      (ConLecheX86.F2.Prove.Kept.WcoreGet.Cells y.S y.B a ∗ Fr2))
    (han : a.n < 2 ^ 64)
    (hmissW : a.n = 0 → probeU y.fe false .whnfCore cur σ = .ok (none, σ)) :
    ExitS (fun a s' => Runs a s' ((cutsS W K L n y R ra t).Tgt ((whnfCoreC (KView.withEnv W) K n).Outcome 0 y R ra t)
        (fuelOf (Cut.proj σ x φ mf P cur) * 2 ^ 66 + rank (Cut.proj σ x φ mf P cur))))
      (Kraken.Labels.label! "whnf_core__proj_kw_miss") s
      (SepProp.Satisfies (ConLecheX86.F2.Prove.Kept.WcoreGet.Cells s.regs.r14.toBitVec s.regs.r15.toBitVec a ∗ Fr2)) := by
  have hC0 := hC
  obtain ⟨h14t, h15t, hal8, harea, hslack, hlimt, hφtop, hsp, hbp, h12, h14, h15, hdf, hkept, hal, hlim, hsppk,
    hP120, hn, hyn, hφy, hpk0, hmod, hrep, hgeo, hext, hacc, hlive, hcheap⟩ := hC0
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, h14t]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, h15t]
  have hSr : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr (hS ▸ hacc.1.1)
  have hback : ∀ m, SepProp.Satisfies (Fr ra t y.a.d y.a.f l P ∗ (KCells (KView.withEnv W) y.S y.B x ∗
        KnotWords y.S y.lim φ y.e ∗ memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R) m ↔
      SepProp.Satisfies (ConLecheX86.F2.Prove.Kept.WcoreGet.Cells s.regs.r14.toBitVec s.regs.r15.toBitVec a ∗ Fr2) m := by
    intro m
    rw [he, kw_memP W heq, hS, hB]
  refine ConLecheX86.F2.Prove.Kept.WcoreGet.InPlace.miss_proj hk a Fr2 s hSr han ?_ ?_
  · intro fl dm hn0'
    refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq (fun m hm => (hback m).mpr hm)
      (proj_go W K L hk H n hbelow y R ra t σ x φ mf P cur hd f { s with status := fl, dmem := dm } l ?_ hbx hφm sn i
        pe hv hf σ x φ (by rw [he]; exact hmissW hn0') hrep (KGeom.refl _) (Store.Ext.refl _) (Nat.le_refl _)
        (fun _ _ _ => rfl))
    exact Com.next W K hC hsp rfl h12 rfl rfl hdf hkept hal hlim hsppk hP120 (Nat.le_refl _) rfl hrep
      (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl) hlive hcheap
  · intro fl dm _
    refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq (fun m hm => (hback m).mpr hm)
      (proj_kwc W K L hk H n hbelow y R ra t σ x φ mf P cur hd f { s with status := fl, dmem := dm } l ?_ hbx hφm sn
        i pe hv hf hdi)
    exact Com.next W K hC hsp rfl h12 rfl rfl hdf hkept hal hlim hsppk hP120 (Nat.le_refl _) rfl hrep
      (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl) hlive hcheap

set_option maxHeartbeats 3200000 in
/-- The projection arm: the lookup, the scrutinee (`whnf` / `whnf_core` cheap), `reduce_proj`. -/
theorem r_proj {k : Nat} (hk : XInfixAt code k) {N : Needs} (H : Hyp W K L N) (n : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K n) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ mf : Nat) (P : List Handle) (cur : Handle) (hd : y.a.d < 2 ^ 64) :
    Reg W K L n y R ra t (.proj σ x φ mf P cur) := by
  show (cutsS W K L n y R ra t).Region _ _
  xenter hk
  obtain ⟨f, hC0, hbx, hφm, sn, i, pe, hv⟩ := hpre
  obtain ⟨h14t, h15t, hal8, harea, hslack, hlimt, hφtop, hsp, hbp, h12, h14, h15, hdf, hkept, hal, hlim, hsppk,
    hP120, hn, hyn, hφy, hpk0, hmod, hrep, hgeo, hext, hacc, hlive, hcheap⟩ := hC0
  refine wpS_exists (fun l => ?_)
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
  show wpS _ _ _ _ (SepProp.Satisfies (Fr ra t y.a.d y.a.f l P ∗ (KCells (KView.withEnv W) y.S y.B x ∗
    KnotWords y.S y.lim φ y.e ∗ memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R))
  have hcur : LiveE σ.store cur := by simp [LiveE, hv]
  have hC : Com W K n f y t σ x φ P (pk t P) (ML W K L f y (mf + 1) P cur) s :=
    ⟨h14t, h15t, hal8, harea, hslack, hlimt, hφtop, hsp, hbp, h12, h14, h15, hdf, hkept, hal,
      hlim, hsppk, hP120, hn, hyn, hφy, hpk0, hmod, hrep, hgeo, hext, hacc, hlive, hcheap⟩
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, h15t]
  have hcur32 : cur < 2 ^ 32 := (Whnf.live_facts hrep.1 hcur).2.2.2.2
  simp only [Fr, KnotWords, LimitCell]
  rw [h56, h8, ← hbp]
  have hok := hrep.1
  obtain ⟨hsnh, hpeh, hpel⟩ := proj_kids hok.wf hv
  have hi64 : i < 2 ^ 64 := ProjAux.proj_fit hok.wf hv
  have hpe32 : pe < 2 ^ 32 := (Whnf.live_facts hok hpel).2.2.2.2
  have hsn32 : sn < 2 ^ 32 := Nat.lt_trans hsnh hcur32
  have hb1 : KnotBelow (KView.withEnv W) K (f + 1) := hn ▸ hbelow
  have hφf : φ ≤ f := by omega
  have hdn : (BitVec.ofNat 64 y.a.d).toNat = y.a.d := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hd
  have hBacc : WrOK s.regs.r15.toBitVec (4 * x.img.us.length) := hB ▸ hacc.1.2.1
  have hF : u64At x.img.us (cur + 2) = pack sn pe ∧ u64At x.img.us (cur + 6) = BitVec.ofNat 64 i :=
    fields_of hok hv
  have hu3 : x.img.us.getD (cur + 3) 0 = BitVec.ofNat 32 pe := (u64At_pack hF.1 hsn32 hpe32).2
  have h4 := node4_span hok hv rfl
  have hr8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) :=
    area_at harea (by rw [hr8]; omega) (by rw [hr8]; omega)
  xrun hk
  ·
    have hf : y.a.f = false := cheap_false (by assumption)
    have hdi0 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat = cur := Whnf.zext32 hbx hcur32
    have hSr : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hS4
    have hBrd : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := RdOK.of_wr hBacc
    have h1240 : y.S + 1240#64 = s.regs.r14.toBitVec + 1240#64 := by rw [hS]
    rcases Bool.eq_false_or_eq_true y.e with he | he
    ·
      simp only [ConLecheX86.Prove.F7.TowerCell, he, Bool.toNat_true]
      rw [h1240]
      xrun hk stops ["whnf_core__proj_kw_call"]
      show ExitS _ (Kraken.Labels.label! "whnf_core__proj_kw_call") _ _
      refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq ?_ (proj_kwc W K L hk H n hbelow y R ra t σ x φ mf P cur hd f _ l ?_ ?_ hφm sn i pe hv hf ?_)
      · intro m1 hm1
        refine SepProp.Satisfies.mono ?_ hm1
        simp only [Fr, KnotWords, LimitCell, ConLecheX86.Prove.F7.TowerCell, he, Bool.toNat_true]
        rw [h56, h8, ← hbp, h1240]
        xent
      · exact Com.next W K hC hsp rfl h12 rfl rfl hdf hkept hal hlim hsppk hP120 (Nat.le_refl _) rfl hrep
          (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl) hlive hcheap
      · exact hbx
      · exact hdi0
    ·
      obtain ⟨a, Fr2, heq, hah, hae, haus, hl2, hl5, hl32, hsok, han, hRB, hRT, hhit, hmiss⟩ :=
        H.t2 y.S y.B y.lim φ y.fe x σ cur (Fr ra t y.a.d y.a.f l P ∗ memRegion y.lo ((pk t P).toNat - y.lo.toNat) ∗ R)
          hrep hcur hacc
      have hback : ∀ m, SepProp.Satisfies (Fr ra t y.a.d y.a.f l P ∗ (KCells (KView.withEnv W) y.S y.B x ∗
            KnotWords y.S y.lim φ y.e ∗ memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R) m ↔
          SepProp.Satisfies (ConLecheX86.F2.Prove.Kept.WcoreGet.Cells s.regs.r14.toBitVec s.regs.r15.toBitVec a ∗ Fr2) m := by
        intro m
        rw [he, kw_memP W heq, hS, hB]
      have hj0 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat < x.img.us.length := by rw [hdi0, ← haus]; omega
      simp only [ConLecheX86.Prove.F7.TowerCell, he, Bool.toNat_false]
      rw [h1240, Whnf.KCells_eq, hB]
      rcases Bool.eq_false_or_eq_true (ConLecheX86.F2.Prove.Kept.smallU x.img.us cur) with hs0 | hs0
      ·
        have htag : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat 0#32)) - 5#32) = false := by
          rw [ConLecheX86.F2.Prove.Kept.TypeGet.tag_ult, hdi0, hs0]; rfl
        xrun hk stops ["whnf_core__proj_kw_t2m", "whnf_core__proj_kw_hit", "whnf_core__proj_kw_miss"]
        · show ExitS _ (Kraken.Labels.label! "whnf_core__proj_kw_t2m") _ _
          refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq (fun m1 hm1 => (hback m1).mp ?_) (ConLecheX86.F2.Prove.Kept.WcoreGet.InPlace.t2m_proj hk a Fr2 _ ?_
            (by rw [hah]; exact hcur32) hsok ?_ hRT (by rw [hah, haus]; exact hs0) ?_ ?_)
          · refine SepProp.Satisfies.mono ?_ hm1
            simp only [Fr, KnotWords, LimitCell, ConLecheX86.Prove.F7.TowerCell, he, Bool.toNat_false]
            rw [h56, h8, ← hbp, h1240, Whnf.KCells_eq, hB]
            xent
          · rw [hah]; exact hdi0
          · exact hSr
          · intro va vc vd fl dm _ hp0
            refine proj_kwm W K L hk H n hbelow y R ra t σ x φ mf P cur hd f _ l ?_ ?_ hφm sn i pe hv hf ?_ he a Fr2 heq han (hmiss hp0)
            · exact Com.next W K hC hsp rfl h12 rfl rfl hdf hkept hal hlim hsppk hP120 (Nat.le_refl _) rfl hrep
                (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl) hlive hcheap
            · exact hbx
            · exact hdi0
          · intro va vc vd fl dm hva hp0
            refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq (fun m1 hm1 => (hback m1).mpr hm1) (proj_kwh W K L hk H n hbelow y R ra t σ x φ mf P cur hd f _ l ?_ ?_ hφm sn i pe hv hf _ ?_ ?_
              (hhit hp0).2)
            · exact Com.next W K hC hsp rfl h12 rfl rfl hdf hkept hal hlim hsppk hP120 (Nat.le_refl _) rfl hrep
                (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl) hlive hcheap
            · exact hbx
            · exact hva
            · rw [he]; exact (hhit hp0).1
        all_goals simp only [htag, Bool.false_eq_true] at *
      ·
        have hj5 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat + 5 < x.img.us.length := by
          rw [hdi0]; have := hl5 (by rw [haus]; exact hs0); rw [haus] at this; omega
        have hp : ConLecheX86.F2.Prove.Kept.WcoreGet.plain a = (x.img.us.getD (cur + 5) 0#32).toNat := by
          rw [ConLecheX86.F2.Prove.Kept.WcoreGet.plain_big (x := a) (by rw [haus, hah]; exact hs0), haus, hah]
        xrun hk stops ["whnf_core__proj_kw_t2m", "whnf_core__proj_kw_hit", "whnf_core__proj_kw_miss"]
        ·
          have hu : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat 0#32)) - 5#32) = false := by assumption
          rw [ConLecheX86.F2.Prove.Kept.TypeGet.tag_ult, hdi0, hs0] at hu
          exact absurd hu (by decide)
        · show ExitS _ (Kraken.Labels.label! "whnf_core__proj_kw_hit") _ _
          have hnz : (x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat + 5) 0#32 == 0#32) = false := by assumption
          rw [hdi0] at hnz
          have hne : ConLecheX86.F2.Prove.Kept.WcoreGet.plain a ≠ 0 := by
            rw [hp]; intro h0
            have : x.img.us.getD (cur + 5) 0#32 = 0#32 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
            rw [this] at hnz; exact absurd hnz (by decide)
          refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq ?_ (proj_kwh W K L hk H n hbelow y R ra t σ x φ mf P cur hd f _ l ?_ ?_ hφm sn i pe hv hf _ ?_ ?_ (hhit hne).2)
          · intro m1 hm1
            refine SepProp.Satisfies.mono ?_ hm1
            simp only [Fr, KnotWords, LimitCell, ConLecheX86.Prove.F7.TowerCell, he, Bool.toNat_false]
            rw [h56, h8, ← hbp, h1240, Whnf.KCells_eq, hB]
            xent
          · exact Com.next W K hC hsp rfl h12 rfl rfl hdf hkept hal hlim hsppk hP120 (Nat.le_refl _) rfl hrep
              (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl) hlive hcheap
          · exact hbx
          · show (BitVec.setWidth 64 (x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat + 5) 0#32)).toNat = _
            rw [hdi0, BitVec.toNat_setWidth, hp]
            have := (x.img.us.getD (cur + 5) 0#32).isLt
            omega
          · rw [he]; exact (hhit hne).1
        · show ExitS _ (Kraken.Labels.label! "whnf_core__proj_kw_miss") _ _
          have hz : x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat + 5) 0#32 = 0#32 := by assumption
          rw [hdi0] at hz
          have hp0 : ConLecheX86.F2.Prove.Kept.WcoreGet.plain a = 0 := by rw [hp, hz]; rfl
          refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq (fun m1 hm1 => (hback m1).mp ?_) (proj_kwm W K L hk H n hbelow y R ra t σ x φ mf P cur hd f _ l ?_ ?_ hφm sn i pe hv hf ?_ he a Fr2 heq han
            (hmiss hp0))
          · refine SepProp.Satisfies.mono ?_ hm1
            simp only [Fr, KnotWords, LimitCell, ConLecheX86.Prove.F7.TowerCell, he, Bool.toNat_false]
            rw [h56, h8, ← hbp, h1240, Whnf.KCells_eq, hB]
            xent
          · exact Com.next W K hC hsp rfl h12 rfl rfl hdf hkept hal hlim hsppk hP120 (Nat.le_refl _) rfl hrep
              (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl) hlive hcheap
          · exact hbx
          · exact hdi0
  ·
    rename_i hc
    have hf := cheap_true hc
    rw [Whnf.KCells_eq, hB]
    have htry : ∀ (vc v8 v10 v11 : UInt64) (fl : StatusFlags) (dm : DataMem),
        ExitS (fun a s' => Runs a s' ((cutsS W K L n y R ra t).Tgt ((whnfCoreC (KView.withEnv W) K n).Outcome 0 y R ra t)
          (fuelOf (Cut.proj σ x φ mf P cur) * 2 ^ 66 + rank (Cut.proj σ x φ mf P cur))))
          (Kraken.Labels.label! "whnf_core__pcs_try")
          { s with
              regs := { s.regs with
                rcx := vc, rdi := ⟨BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)⟩,
                r8 := v8, r10 := v10, r11 := v11 },
              status := fl, dmem := dm }
          (SepProp.Satisfies ((Saved ra t ∗ s.regs.rbp.toBitVec ↦₆₄ BitVec.ofNat 64 y.a.d ∗ (s.regs.rbp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 y.a.f.toNat ∗
          LocCells s.regs.rbp.toBitVec l ∗ memRegion (s.regs.rbp.toBitVec + 80#64) 8 ∗ PendAt (pk t P) P) ∗
          ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us ∗ Whnf.KRest (KView.withEnv W) y.S s.regs.r15.toBitVec x) ∗
            ((s.regs.r14.toBitVec + 56#64) ↦₆₄ y.lim ∗ ConLecheX86.Prove.F7.FuelCell y.S φ ∗
            ConLecheX86.Prove.F7.TowerCell y.S y.e) ∗ memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R)) := by
      intro vc v8 v10 v11 fl dm
      refine exit_runs (fun m1 hm1 => ?_)
      xgoto hk hm1
      xrun hk
      wcallK2 (hbelow f (by omega)).whnfCore with
        (⟨y.S, y.B, y.fe, x, σ, φ, y.e, y.lo, y.lim, ⟨pe, true, y.a.d⟩⟩ : KArgs (KView.withEnv W) HFD) (frame := F1)
      case hmem =>
        simp only [KAt, KnotWords, LimitCell, Whnf.KCells_eq]
        rw [hB, h56, hsp]
        xent
      case h14 => exact hS.symm
      case h15 => exact hB.symm
      case hregs =>
        refine ⟨?_, ?_, ?_, hpel⟩
        · show (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat = pe
          rw [hbx]; exact unit_val hu3 hpe32
        · first | rfl | decide | simp
        · exact hdn
      case hrep => exact hrep
      case hn => show φ ≤ f; omega
      case htop => show φ ≤ fuelTop; omega
      case hlo => exact hslack
      case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
      case hacc => exact hacc
      case hxacc => trivial
      case harea => exact harea8
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (rmC.out_end_of _ hg' h14 h15 hkept (Whnf.end_any hm' (by xent))))
      case hret =>
        intro s2 c2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        obtain ⟨hr2, hl2⟩ := hres2
        have hφ2' : φ2 ≤ φ := hφ2
        have hc232 : c2 < 2 ^ 32 := (Whnf.live_facts hrep2.1 hl2).2.2.2.2
        simp only [KAt]
        have hgeo12 : KGeom (KView.withEnv W) x x2 := hgeo2
        have hext12 : σ.store.Ext σ2.store := hext2
        have hext12_pk := hext2_pk
        have hacc2 : KAcc (KView.withEnv W) y.S y.B x2 := hacc.of_geom hgeo12
        have hok2 := hrep2.1
        have hv2 : σ2.store.viewE? cur = some (.proj sn i pe) := hext12.viewE? hv
        have hF2 : u64At x2.img.us (cur + 2) = pack sn pe ∧
            u64At x2.img.us (cur + 6) = BitVec.ofNat 64 i := fields_of hok2 hv2
        have hu22 : x2.img.us.getD (cur + 2) 0 = BitVec.ofNat 32 sn := (u64At_pack hF2.1 hsn32 hpe32).1
        have h42 := node4_span hok2 hv2 rfl
        have hBacc2 : WrOK s.regs.r15.toBitVec (4 * x2.img.us.length) := hB ▸ hacc2.1.2.1
        rw [Whnf.KCells_eq, hB]
        xrun hk
        wcallK2 (H.rp f hb1) with
          (⟨y.S, y.B, y.fe, x2, σ2, φ2, y.e, y.lo, y.lim, ⟨sn, i, c2, y.a.d⟩⟩ : KArgs (KView.withEnv W) RP)
          (frame := F4)
        case hmem =>
          simp only [KAt, KnotWords, LimitCell, Whnf.KCells_eq]
          rw [hB, hsp]
          xent
        case h14 => exact hS.symm
        case h15 => exact hB.symm
        case hregs =>
          refine ⟨?_, ?_, ?_, ?_, ProjAux.proj_name hok2.wf hv2, hl2⟩
          · show (BitVec.setWidth 64 (x2.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = sn
            rw [hbx]; exact unit_val hu22 hsn32
          · show (u64At x2.img.us (s.regs.rbx.toBitVec.toNat + 6)).toNat = i
            rw [hbx, hF2.2, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hi64
          · exact Whnf.zext32 hr2 hc232
          · exact hdn
        case hrep => exact hrep2
        case hn => show φ2 ≤ f; omega
        case htop => show φ2 ≤ fuelTop; omega
        case hlo => exact hslack
        case hneed =>
          show y.lo.toNat + N.nr + 8 ≤ s.regs.rsp.toBitVec.toNat
          have := H.hnr; unfold cStackSlack at hslack this; omega
        case hacc => exact hacc2
        case hxacc => trivial
        case harea => exact harea8
        case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (rmC.out_end_of _ hg' h14 h15 hkept (Whnf.end_any hm' (by xent))))
        case hret =>
          intro s3 v3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
          have hφ3' : φ3 ≤ φ2 := hφ3
          simp only [KAt]
          xrun hk
          ·
            rename_i hz3
            cases v3 with
            | none => exact (Whnf.rax_none hres3 hz3).elim
            | some m' =>
            obtain ⟨hr3, hl3⟩ := hres3
            have hext3' : σ.store.Ext σ3.store := hext12.trans hext3
            have hext3'_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext12 hext3 hext12_pk hext3_pk)
            xcut (.contk σ3 x3 φ3 mf P cur m')
            · exact ⟨f, Com.next W K hC hsp rfl h12 rfl rfl (by first | rfl | exact hdf) hkept hal hlim hsppk hP120
                (by omega) (ProjAux.proj_cheap_some hv hf hm2 hm3) hrep3 (hgeo12.trans hgeo3) hext3' hext3'_pk
                (fun p hp => (hlive p hp).ext hext3') hcheap, hbx, hr3, hcur.ext hext3', hl3, by omega⟩
            · show ∃ _ : Loc, _
              refine ⟨l, ?_⟩
              rw [hsp] at hm
              simp only [Fr]
              rw [← hbp]
              xsep hm
            · show φ3 * 2 ^ 66 + (2 ^ 64 + 3) < φ * 2 ^ 66 + (2 ^ 65 + 2)
              omega
          ·
            rename_i hz3 _
            cases v3 with
            | some m' =>
              obtain ⟨hr3, hl3⟩ := hres3
              obtain ⟨h0, -, -, -, -⟩ := Whnf.live_facts hrep3.1 hl3
              exact (Whnf.rax_some hr3 h0 hz3).elim
            | none =>
            have hext3' : σ.store.Ext σ3.store := hext12.trans hext3
            have hext3'_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext12 hext3 hext12_pk hext3_pk)
            xcut (.finish σ3 x3 φ3 P cur)
            · exact ⟨f, Com.next W K hC hsp rfl h12 rfl rfl (by first | rfl | exact hdf) hkept hal hlim hsppk hP120
                (by omega) (ProjAux.proj_cheap_none hv hf hm2 hm3) hrep3 (hgeo12.trans hgeo3) hext3' hext3'_pk
                (fun p hp => (hlive p hp).ext hext3') hcheap, Whnf.zext32 hbx hcur32, hcur.ext hext3'⟩
            · show ∃ _ : Loc, _
              refine ⟨l, ?_⟩
              rw [hsp] at hm
              simp only [Fr]
              rw [← hbp]
              xsep hm
            · show φ3 * 2 ^ 66 + 2 ^ 64 < φ * 2 ^ 66 + (2 ^ 65 + 2)
              omega
    xrun hk stops ["whnf_core__pcs_walk"]
    obtain ⟨hh, hfh, hlh⟩ := ConLecheX86.Hand.Prove.F7.WcSkip.fn_some hok.wf pe hpel
    refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq (fun m hm => SepProp.Satisfies.mono (by dsimp only; xent) hm)
      (ConLecheX86.Hand.Prove.F7.WcSkip.pcs_walk (Q := (Saved ra t ∗ s.regs.rbp.toBitVec ↦₆₄ BitVec.ofNat 64 y.a.d ∗ (s.regs.rbp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 y.a.f.toNat ∗
          LocCells s.regs.rbp.toBitVec l ∗ memRegion (s.regs.rbp.toBitVec + 80#64) 8 ∗ PendAt (pk t P) P) ∗
          (Whnf.KRest (KView.withEnv W) y.S s.regs.r15.toBitVec x ∗
            ((s.regs.r14.toBitVec + 56#64) ↦₆₄ y.lim ∗ ConLecheX86.Prove.F7.FuelCell y.S φ ∗
            ConLecheX86.Prove.F7.TowerCell y.S y.e) ∗ memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R) hk hok hh pe _ ?_ hpel hfh (RdOK.of_wr hBacc)
        (fun v fl dm hvx => ?_))
    · show (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat = pe
      rw [hbx]; exact unit_val hu3 hpe32
    refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq (M' := SepProp.Satisfies ((Saved ra t ∗ s.regs.rbp.toBitVec ↦₆₄ BitVec.ofNat 64 y.a.d ∗ (s.regs.rbp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 y.a.f.toNat ∗
          LocCells s.regs.rbp.toBitVec l ∗ memRegion (s.regs.rbp.toBitVec + 80#64) 8 ∗ PendAt (pk t P) P) ∗
          ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us ∗ Whnf.KRest (KView.withEnv W) y.S s.regs.r15.toBitVec x) ∗
            ((s.regs.r14.toBitVec + 56#64) ↦₆₄ y.lim ∗ ConLecheX86.Prove.F7.FuelCell y.S φ ∗
            ConLecheX86.Prove.F7.TowerCell y.S y.e) ∗ memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R))
      (fun m hm => SepProp.Satisfies.mono (by dsimp only; xent) hm) ?_
    obtain ⟨vh, hvh⟩ := Option.isSome_iff_exists.mp hlh
    obtain ⟨htag, hfld, hh2, hh3, hh32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvh
    have hb0 : v.toBitVec.toNat < x.img.us.length := by omega
    have hb2 : v.toBitVec.toNat + 2 < x.img.us.length := by omega
    refine exit_runs (fun m0 hm0 => ?_)
    xgoto hk hm0
    xrun hk stops ["whnf_core__pcs_try"]
    all_goals try exact htry _ _ _ _ _ _
    rename_i h4
    rw [hvx] at h4
    have h4' : tagOf (.e vh) = 4 := by rw [← htag, ← ConLecheX86.F2.Prove.F5.Spine.tag_byte, h4]; rfl
    obtain ⟨cn, us', rfl⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_const_tag h4'
    have hfld' : u64At x.img.us (hh + 2) = pack cn us' := hfld
    obtain ⟨vn, hvn⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.const_name' hok.wf hvh
    obtain ⟨Ls, hL⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.const_us hok.wf hvh
    obtain ⟨-, hus2, hus32⟩ := ConLecheX86.F2.Prove.F7.WhnfCore.R3Aux.ls_word hok hL
    obtain ⟨hcn2, hcn32⟩ := ConLecheX86.F2.Prove.F7.WhnfCore.R3Aux.node_lt hok hvn
    simp only [Handle] at hus32 hus2 hcn32 hcn2 hfld'
    obtain ⟨hcnu0, -⟩ := u64At_pack hfld' hcn32 hus32
    have hcnu : x.img.us.getD (hh + 2) 0#32 = BitVec.ofNat 32 cn := hcnu0
    have hcnv : (BitVec.setWidth 64 (x.img.us.getD (v.toBitVec.toNat + 2) 0#32)).toNat = cn := by
      rw [hvx, hcnu]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext hcn32
    have hnwl := ConLecheX86.F2.Prove.Env.name_word_lt_nat hok hvn
    have hb4 : (BitVec.setWidth 64 (x.img.us.getD (v.toBitVec.toNat + 2) 0#32)).toNat + 4 <
        x.img.us.length := by omega
    simp only [Whnf.KRest, ConLecheX86.Prove.F7.FuelCell]
    rw [show (KView.withEnv W).envCells y.S s.regs.r15.toBitVec x.env = ConLecheX86.Prove.Env.EnvCells y.S x.env
      from rfl]
    simp only [ConLecheX86.Prove.Env.EnvCells]
    rw [hS]
    xrun hk stops ["whnf_core__pcs_try"]
    all_goals try
      refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq (M' := SepProp.Satisfies ((Saved ra t ∗ s.regs.rbp.toBitVec ↦₆₄ BitVec.ofNat 64 y.a.d ∗ (s.regs.rbp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 y.a.f.toNat ∗
          LocCells s.regs.rbp.toBitVec l ∗ memRegion (s.regs.rbp.toBitVec + 80#64) 8 ∗ PendAt (pk t P) P) ∗
          ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us ∗ Whnf.KRest (KView.withEnv W) y.S s.regs.r15.toBitVec x) ∗
            ((s.regs.r14.toBitVec + 56#64) ↦₆₄ y.lim ∗ ConLecheX86.Prove.F7.FuelCell y.S φ ∗
            ConLecheX86.Prove.F7.TowerCell y.S y.e) ∗ memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R))
        (fun m hm => ?_) (htry _ _ _ _ _ _)
      refine SepProp.Satisfies.mono ?_ hm
      rw [← hS]
      simp only [Whnf.KRest, ConLecheX86.Prove.F7.FuelCell]
      rw [show (KView.withEnv W).envCells y.S s.regs.r15.toBitVec x.env = ConLecheX86.Prove.Env.EnvCells y.S x.env
        from rfl]
      simp only [ConLecheX86.Prove.Env.EnvCells]
      xent
    rename_i hnz
    rw [hcnv] at hnz ⊢
    have hw0 : (x.img.us.getD (cn + 4) 0#32).toNat ≠ 0 := ConLecheX86.F2.Prove.Env.u32_ne_zero hnz
    have hnwv := ConLecheX86.F2.Prove.Env.nw_toNat x.img.us cn
    have hw : ConLecheX86.F2.Prove.Env.nw x.img.us cn ≠ 0 := by rw [hnwv]; exact hw0
    obtain ⟨c, hfind, hcrec⟩ := ConLecheX86.F2.Prove.Env.findV_P hrep.2.2.1.1 hvn hw
    have hol := hcrec.1
    have het := hrep.2.2.1.1.et_le
    have hgeoE := hrep.2.2.1.1.eb_geom
    have hS1 : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hS4
    have hE1 : RdOK x.env.eb (8 * x.env.ews.length) := RdOK.of_wr hacc.2.2.1.1
    have hu32 := (x.img.us.getD (cn + 4) 0#32).isLt
    have hix : (BitVec.setWidth 64 (x.img.us.getD (cn + 4) 0#32) * 8#64).toNat / 8 =
        ConLecheX86.F2.Prove.Env.nw x.img.us cn := by
      rw [ConLecheX86.F2.Prove.Env.sw64_u32_mul8, BitVec.toNat_ofNat, hnwv]; omega
    have hφ64 : φ < 2 ^ 64 := by unfold fuelTop at hφtop; omega
    xrun hk stops ["whnf_core__pcs_try"]
    all_goals try
      refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq (M' := SepProp.Satisfies ((Saved ra t ∗ s.regs.rbp.toBitVec ↦₆₄ BitVec.ofNat 64 y.a.d ∗ (s.regs.rbp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 y.a.f.toNat ∗
          LocCells s.regs.rbp.toBitVec l ∗ memRegion (s.regs.rbp.toBitVec + 80#64) 8 ∗ PendAt (pk t P) P) ∗
          ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us ∗ Whnf.KRest (KView.withEnv W) y.S s.regs.r15.toBitVec x) ∗
            ((s.regs.r14.toBitVec + 56#64) ↦₆₄ y.lim ∗ ConLecheX86.Prove.F7.FuelCell y.S φ ∗
            ConLecheX86.Prove.F7.TowerCell y.S y.e) ∗ memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R))
        (fun m hm => ?_) (htry _ _ _ _ _ _)
      refine SepProp.Satisfies.mono ?_ hm
      rw [← hS]
      simp only [Whnf.KRest, ConLecheX86.Prove.F7.FuelCell]
      rw [show (KView.withEnv W).envCells y.S s.regs.r15.toBitVec x.env = ConLecheX86.Prove.Env.EnvCells y.S x.env
        from rfl]
      simp only [ConLecheX86.Prove.Env.EnvCells]
      xent
    all_goals try
      xend
      exact rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf hkept
        (Whnf.end_any hm (by xent))
    rename_i hk5 hk6 hg hfu
    rw [hix] at hk5 hk6
    have hφ2 : 2 ≤ φ := ConLecheX86.Hand.Prove.F7.WcSkip.fuel_ge2 (by assumption) hφ64
    obtain ⟨f', hf'⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hnc : ∀ cv a b c', y.fe.findV σ.store cn ≠ some (.ctorInfo cv a b c') := by
      intro cv a b c' h
      rw [hfind] at h
      cases h
      exact ConLecheX86.Hand.Prove.F7.WcSkip.kind_ne_ctor hcrec hk5 cv a b c' rfl
    have hnr : ∀ cv mI rP isK rules, y.fe.findV σ.store cn ≠ some (.recInfo cv mI rP isK rules) := by
      intro cv mI rP isK rules h
      rw [hfind] at h
      cases h
      exact ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_kind_ne hcrec hk6 cv mI rP isK rules rfl
    obtain ⟨hw1, hr1⟩ := ConLecheX86.Hand.Prove.F7.WcSkip.skip_model (L := L) (fe := y.fe) (e := y.e)
      (k := K y.fe f' y.e) (d := y.a.d) (c := true) (m := 4611686018427387903) (sn := sn)
      (i := i) hok.wf hpel hfh hvh ⟨Ls.length, by simp only [Store.lsLen?, hL, Option.map_some]⟩ hnr hnc
    have hw1' : (K y.fe f y.e).whnfCore true y.a.d pe σ = .ok (pe, σ) := by
      rw [hf', H.hKC, ConLecheX86.Prove.F7.WhnfCore.fuel_succ]; exact hw1
    rw [ConLecheX86.Hand.Prove.F7.WcSkip.fuel_sub2 hφ2 hφ64]
    xcut (.finish σ x (φ - 2) P cur)
    · exact ⟨f, Com.next W K hC hsp rfl h12 rfl rfl (by first | rfl | exact hdf) hkept hal hlim hsppk hP120
        (by omega) (ProjAux.proj_cheap_none hv hf hw1' hr1) hrep (KGeom.refl _) (Store.Ext.refl _)
        (fun _ _ _ => rfl) hlive hcheap, Whnf.zext32 hbx hcur32, hcur⟩
    · show ∃ _ : Loc, _
      refine ⟨l, ?_⟩
      simp only [Fr]
      rw [← hbp, Whnf.KCells_eq_at _ _ hB.symm]
      simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, Whnf.KRest]
      rw [show (KView.withEnv W).envCells y.S y.B x.env = ConLecheX86.Prove.Env.EnvCells y.S x.env from rfl]
      simp only [ConLecheX86.Prove.Env.EnvCells]
      rw [hS, hB]
      xsep hm
    · show (φ - 2) * 2 ^ 66 + 2 ^ 64 < φ * 2 ^ 66 + (2 ^ 65 + 2)
      omega

end ConLecheX86.F2.Prove.F7.WhnfCore
