import ConLecheX86.F2.Prove.F7.WcR3Base

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLeche

open ConLecheX86.Hand.Model.ProjLazy
open ConLecheX86.Link.Head (whnfCoreLoopWF2 whnfCoreStepWF2 wmProjHF2 wmPm WmFns)

namespace ConLecheX86.F2.Prove.F7.WhnfCore

open ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore
open ConLecheX86.Prove.F7.WhnfCore.R3Aux
open ConLecheX86.F2.Prove.F7.WhnfCore.R3Aux

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : WcL)

set_option maxHeartbeats 4000000 in
/-- **From `whnf_core__app_k`**, given the walk behind the found record (`AppEf`): the frame built, the head's tests, the
name's record. -/
theorem app_k_of {k : Nat} (hk : XInfixAt code k) {N : Needs} (H : Hyp W K L N) (f : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K (f + 1)) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ mf : Nat) (P : List Handle) (cur : Handle)
    (hd : y.a.d < 2 ^ 64) (n0 : Nat) (hn0 : φ * 2 ^ 66 + 2 ^ 65 < n0) (l : Loc) (s : MachineData)
    (hcom : Com W K (f + 1) f y t σ x φ P (pk t P) (ML W K L f y (mf + 1) P cur) s)
    (hbx : s.regs.rbx.toBitVec.toNat = cur) (hφm : φ ≤ mf) (a0 b0 : Handle)
    (hvc : σ.store.viewE? cur = some (.app a0 b0)) (kk hh : Nat) (hnk : Red.numArgsS σ.store cur 0 = some kk)
    (hfn : Red.appFnS σ.store cur = some hh) (hrax : s.regs.rax.toBitVec.toNat = kk)
    (hrdx : s.regs.rdx.toBitVec.toNat = hh)
    (hEf : ∀ cn us, σ.store.viewE? hh = some (.const cn us) → AppEf W K L f y R ra t σ x φ P cur n0 l s kk hh cn) :
    ExitS (fun a s' => Runs a s' ((cuts W K L (f + 1) y R ra t).Tgt
        ((whnfCoreC (KView.withEnv W) K (f + 1)).Outcome 0 y R ra t) n0))
      (Kraken.Labels.label! "whnf_core__app_k") s
      (SepProp.Satisfies (KAt (KView.withEnv W) y x φ emp (pk t P) (Fr L.r ra t y.a.d y.a.f l P ∗ R))) := by
  refine exit_runs (fun m0 hm0 => ?_)
  xgoto hk hm0
  have hcom0 := hcom
  obtain ⟨hS14, hB15, hal8, harea, hlo, hlimt, hφtop, hsp, hbp, h12, h14, h15, hdf, hkept, hal, hlim, hsppk,
    hP120, -, hφn, hφ1, hpk0, hmod, hrep, hgeo, hext, hacc, hpl, hch⟩ := hcom0
  have hok := hrep.1
  have hcur : ConLecheX86.F2.Prove.F7.KeyE σ.store cur := ConLecheX86.F2.Prove.F7.KeyE.of_view hvc (fun _ _ => nofun)
  obtain ⟨hc0, hc3, hlen, hci, hc32⟩ := ConLecheX86.F2.Prove.F7.Whnf.live_facts hok hcur.live
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14, hS14]
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15, hB15]
  have hbx' : s.regs.rbx.toBitVec = BitVec.ofNat 64 cur := bv_of_toNat hbx
  refine wpS_subst
    { s with
        regs := { s.regs with
          rbp := UInt64.ofBitVec (fb t), rsp := UInt64.ofBitVec (pk t P), r14 := UInt64.ofBitVec y.S,
          r15 := UInt64.ofBitVec y.B, rbx := UInt64.ofBitVec (BitVec.ofNat 64 cur) } }
    (by rw [← hbp, ← hsp, ← h14', ← h15', ← hbx']) ?_
  have hlo120 : y.lo.toNat + cStackSlack ≤ (pk t P).toNat + 120 := by omega
  have hsl8 : y.lo.toNat + 8 ≤ (pk t P).toNat := by unfold cStackSlack at hlo120; omega
  have hpkt : (pk t P).toNat = t.regs.rsp.toBitVec.toNat - 120 - 16 * P.length := by
    unfold pk fb; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have harea8 : StackArea y.lo (pk t P - 8#64) := by
    have := harea.below (n := 128 + 16 * P.length) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (128 + 16 * P.length) = pk t P - 8#64 by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega] at this
  have hfw : WrOK (fb t) 88 := by
    refine harea.2.2.within ?_
    have := t.regs.rsp.toBitVec.isLt; have := y.lo.isLt
    unfold fb; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  obtain ⟨hv, hhv, hna⟩ := appFnS_head cur hh hfn
  obtain ⟨htag, hfld, hh1, hh2, hh32⟩ := live_facts3 hok hhv
  have hu3 : 3 ≤ (Node.e hv).units := by
    unfold Node.units
    split
    · omega
    · have := two_le_words (Node.e hv); omega
  have hkk := numArgs_le cur 0 kk hnk
  refine wpS_set_rax_rdx (a := BitVec.ofNat 64 kk) (d := BitVec.ofNat 64 hh) (bv_of_toNat hrax)
    (bv_of_toNat hrdx) ?_
  simp only [KAt, KCells, StoreCells2, Fr, LocCells]
  have hBw : RdOK y.B (4 * x.img.us.length) := hacc.1.2.1
  have hcurN : (BitVec.ofNat 64 cur).toNat = cur := by simp only [BitVec.toNat_ofNat]; omega
  have hkkN : (BitVec.ofNat 64 kk).toNat = kk := by simp only [BitVec.toNat_ofNat]; omega
  have hhhN : (BitVec.ofNat 64 hh).toNat = hh := by simp only [BitVec.toNat_ofNat]; omega
  have hbh0 : (BitVec.ofNat 64 hh).toNat < x.img.us.length := by rw [hhhN]; omega
  have hbh2 : (BitVec.ofNat 64 hh).toNat + 2 < x.img.us.length := by rw [hhhN]; omega
  have htag' : fld (hdrAt x.img.us (BitVec.ofNat 64 hh).toNat) 0 8 = tagOf (.e hv) := by
    rw [hhhN]; exact htag
  xstep 15
  rotate_left 5
  · xrun hk
    rename_i h6 h11 h4 h8 h1
    have hst := r3_stuck_tag hna (r3_tag_neU htag' (by omega) h6) (r3_tag_neU htag' (by omega) h11)
      (r3_tag_neU htag' (by omega) h8) (r3_tag_neU htag' (by omega) h1)
    have hnc := r3_notconst_tag (r3_tag_neU htag' (by omega) h4)
    xcut (.finish σ x φ P cur)
    · refine ⟨f, com_re hcom ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Nat.le_refl _)
        (hmod.trans (app_done hvc hfn hhv hst (stuck_notconst hhv hnc))) hrep (KGeom.refl _)
        (Store.Ext.refl _) (fun _ _ _ => rfl) hpl, zx32 hcurN hc32, hcur⟩
      all_goals first | rfl | exact hkept | exact hdf | exact UInt64.toBitVec_inj.mp h14'.symm | exact UInt64.toBitVec_inj.mp h15'.symm
    · refine ⟨{ l with w16 := BitVec.ofNat 64 kk, w32 := BitVec.ofNat 64 hh }, ?_⟩
      simp only [Fr, LocCells, KCells, StoreCells2]
      xsep hm
    · simp only [fuelOf, rank]
      exact app_k_meas (by omega) (by first | exact Nat.le_refl _ | exact Nat.pow_le_pow_right (by decide) (by decide)) hn0
  all_goals try
    rename_i htg
    xcut (.ns σ x φ mf P cur kk hh)
    · refine ⟨f, com_re hcom ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Nat.le_refl _) hmod hrep (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl) hpl,
        hcurN, hφm, ⟨a0, b0, hvc⟩, hfn, hnk, hv, hhv, r3_ns_tag (r3_tag_eqU htag' (by omega) htg) (by omega)⟩
      all_goals first | rfl | exact hkept | exact hdf | exact UInt64.toBitVec_inj.mp h14'.symm | exact UInt64.toBitVec_inj.mp h15'.symm
    · refine ⟨{ l with w16 := BitVec.ofNat 64 kk, w32 := BitVec.ofNat 64 hh }, hkkN, hhhN, ?_⟩
      simp only [Fr, LocCells, KCells, StoreCells2]
      xsep hm
    · simp only [fuelOf, rank]
      exact app_k_meas (by omega) (by first | exact Nat.le_refl _ | exact Nat.pow_le_pow_right (by decide) (by decide)) hn0
  rename_i h6 h11 h4
  refine exit_runs (fun m1 hm1 => ?_)
  xgoto hk hm1
  xstep 2
  obtain ⟨cn, us, rfl⟩ := r3_const_tag (r3_tag_eqU htag' (by omega) h4)
  have hfld' : u64At x.img.us (hh + 2) = pack cn us := hfld
  have hu8 : (Node.e (NodeE.const cn us)).units = 8 := by simp [Node.units, Node.small, Node.words]
  obtain ⟨vn, hvn⟩ := const_name' hok.wf hhv
  obtain ⟨Ls, hL⟩ := const_us hok.wf hhv
  obtain ⟨hLw, hus2, hus32⟩ := ls_word hok hL
  obtain ⟨hcn2, hcn32⟩ := node_lt hok hvn
  simp only [Handle] at hus32 hus2 hcn32 hcn2 hLw hfld'
  obtain ⟨hcnu, husu0⟩ := u64At_pack hfld' hcn32 hus32
  have husu : x.img.us.getD (hh + 3) 0 = BitVec.ofNat 32 us := husu0
  have hrdi1 : (BitVec.setWidth 64 (x.img.us.getD ((BitVec.ofNat 64 hh).toNat + 2) 0#32)).toNat = cn := by
    rw [hhhN]; exact unit_val hcnu hcn32
  have hnw := ConLecheX86.F2.Prove.Env.name_word_lt_nat hok hvn
  have hcnN : (BitVec.ofNat 64 cn).toNat = cn := by simp only [BitVec.toNat_ofNat]; omega
  have hef := hEf cn us hhv
  have hSr : RdOK y.S 4096 := RdOK.of_wr hacc.1.1
  refine wpS_set_rdi (a := BitVec.ofNat 64 cn) (bv_of_toNat hrdi1) ?_
  rw [show (KView.withEnv W).envCells y.S y.B x.env = EnvCells y.S x.env from rfl]
  simp only [EnvCells]
  xrun hk stops ["whnf_core__ef_a_k"]
  rotate_left
  ·
    refine wpS_callEnvFind W (F := Fr L.r ra t y.a.d y.a.f { l with w16 := BitVec.ofNat 64 kk, w32 := BitVec.ofNat 64 hh } P ∗ R)
      (by xtgt) H.ef y x σ φ emp cn ?hmem2 rfl rfl ?hrdi2 ⟨vn, hvn⟩ hrep (by unfold fuelTop at hφtop; omega) hacc harea8 hsl8 hal hdf
      ?hret2 ?hend2
    case hmem2 =>
      simp only [KAt, KCells, StoreCells2, Fr, LocCells]
      rw [show (KView.withEnv W).envCells y.S y.B x.env = EnvCells y.S x.env from rfl]
      simp only [EnvCells]
      xent
    case hrdi2 => exact hcnN
    case hend2 =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (rmC.out_end_of (KView.withEnv W) hg' (UInt64.toBitVec_inj.mp hS14.symm)
        (UInt64.toBitVec_inj.mp hB15.symm) hkept (r3_end_any hm' (by xent))))
    case hret2 =>
      intro s2 φ' hφ' hfa _ _ _ _
      simp only [afterCall] at ⊢
      cases hfind : y.fe.findV σ.store cn with
      | none =>
        simp only [FindAns, hfind, afterCall] at hfa
        refine wpS_set_rax (a := 0#64) hfa.1 ?_
        xrun hk
        xcut (.finish σ x φ' P cur)
        · refine ⟨f, com_re hcom ?_ ?_ ?_ ?_ ?_ ?_ ?_ hφ'
            (hmod.trans (app_done hvc hfn hhv rfl (stuck_norec hhv ?_))) hrep (KGeom.refl _)
            (Store.Ext.refl _) (fun _ _ _ => rfl) hpl, zx32 hcurN hc32, hcur⟩
          all_goals first | rfl | exact hkept | exact hdf | exact UInt64.toBitVec_inj.mp h14'.symm | exact UInt64.toBitVec_inj.mp h15'.symm | skip
          intro _ _ _ _ _ h; rw [hfind] at h; cases h
        · refine ⟨{ l with w16 := BitVec.ofNat 64 kk, w32 := BitVec.ofNat 64 hh }, ?_⟩
          simp only [KAt, Fr, LocCells, KCells, StoreCells2] at hm ⊢
          xsep hm
        · simp only [fuelOf, rank]
          exact app_k_meas (by omega) (by first | exact Nat.le_refl _ | exact Nat.pow_le_pow_right (by decide) (by decide)) hn0
      | some ci =>
        simp only [FindAns, hfind, afterCall] at hfa
        have hne := ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero hrep.2.2.1.1 hfa
        xrun hk stops ["whnf_core__ef_a_k"]
        refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq (fun m hm => hm)
          (hef _ φ' ci hφ' hfind ?hcr ?b1 ?b2 ?b3 ?b4 ?b5 ?b6 ?b7 ?b8)
        case hcr => exact hfa
        all_goals first | rfl | exact hdf
  ·
    rename_i hnz
    rw [hcnN] at hnz
    obtain ⟨ci, hfv, hcr⟩ := ConLecheX86.Hand.Prove.Env.FindInline.crecAt hrep.2.2.1.1 hvn rfl hnz
    refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq (fun m hm => ?imem)
      (hef _ φ ci (Nat.le_refl _) hfv ?icr ?i1 ?i2 ?i3 ?i4 ?i5 ?i6 ?i7 ?i8)
    case icr =>
      simp only [hcnN]
      exact hcr
    case imem =>
      simp only [KAt, KCells, StoreCells2, Fr, LocCells] at hm ⊢
      rw [show (KView.withEnv W).envCells y.S y.B x.env = EnvCells y.S x.env from rfl]
      simp only [EnvCells]
      xsep hm
    all_goals first | rfl | exact hdf

end ConLecheX86.F2.Prove.F7.WhnfCore
