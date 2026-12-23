import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F7.WcR3Aux
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.Prove.F7.WcR4Aux
import ConLecheX86.Hand.Prove.F7.WcFill
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.Hand.Prove.Env.FindInline

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLeche

open ConLecheX86.Hand.Model.ProjLazy
open ConLecheX86.Link.Head (whnfCoreLoopWF2 whnfCoreStepWF2 wmProjHF2 wmPm WmFns)

namespace ConLecheX86.F2.Prove.F7.WhnfCore

open ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore
open ConLecheX86.Prove.F7.WhnfCore.R3Aux hiding ls_word node_lt ls_len_lt findV_name app_done app_cont
  stuck_iota_none stuck_iota_some crec_split3 live_facts3 wpS_callSpineFillR r3_kat_free com_re
open ConLecheX86.F2.Prove.F7.WhnfCore.R3Aux

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : WcL)

/-- A measure `φ' * 2 ^ 66 + r` with `φ' ≤ φ` and `r ≤ 2 ^ 65` is below any `n0` above `φ * 2 ^ 66 + 2 ^ 65`. -/
theorem app_k_meas {φ φ' r n0 : Nat} (hφ : φ' ≤ φ) (hr : r ≤ 2 ^ 65) (hn0 : φ * 2 ^ 66 + 2 ^ 65 < n0) :
    φ' * 2 ^ 66 + r < n0 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right _ hφ) hr) hn0

set_option maxHeartbeats 4000000 in
/-- **From `whnf_core__app_k`**: the frame built, the spine's length `kk` in `rax` and its head `hh` in `rdx` (what
`spine_len` returns); the head's tests; a stuck head: `env_find`, the tests, buffer A, the fill loop, `iota_rec`,
`mk_app_n`; else `whnf_core__ns`. Every cut it reaches has a measure below `n0`. -/
theorem app_k {k : Nat} (hk : XInfixAt code k) {N : Needs} (H : Hyp W K L N) (f : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K (f + 1)) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ mf : Nat) (P : List Handle) (cur : Handle)
    (hd : y.a.d < 2 ^ 64) (n0 : Nat) (hn0 : φ * 2 ^ 66 + 2 ^ 65 < n0) (l : Loc) (s : MachineData)
    (hcom : Com W K (f + 1) f y t σ x φ P (pk t P) (ML W K L f y (mf + 1) P cur) s)
    (hbx : s.regs.rbx.toBitVec.toNat = cur) (hφm : φ ≤ mf) (a0 b0 : Handle)
    (hvc : σ.store.viewE? cur = some (.app a0 b0)) (kk hh : Nat) (hnk : Red.numArgsS σ.store cur 0 = some kk)
    (hfn : Red.appFnS σ.store cur = some hh) (hrax : s.regs.rax.toBitVec.toNat = kk)
    (hrdx : s.regs.rdx.toBitVec.toNat = hh) :
    ExitS (fun a s' => Runs a s' ((cuts W K L (f + 1) y R ra t).Tgt
        ((whnfCoreC (KView.withEnv W) K (f + 1)).Outcome 0 y R ra t) n0))
      (Kraken.Labels.label! "whnf_core__app_k") s
      (SepProp.Satisfies (KAt (KView.withEnv W) y x φ emp (pk t P) (Fr ra t y.a.d y.a.f l P ∗ R))) := by
  refine exit_runs (fun m0 hm0 => ?_)
  xgoto hk hm0
  have hcom0 := hcom
  obtain ⟨hS14, hB15, hal8, harea, hlo, hlimt, hφtop, hsp, hbp, h12, h14, h15, hdf, hkept, hal, hlim, hsppk,
    hP120, -, hφn, hφ1, hpk0, hmod, hrep, hgeo, hext, hacc, hpl, hch⟩ := hcom0
  have hok := hrep.1
  have hcur : LiveE σ.store cur := by rw [LiveE, hvc]; rfl
  obtain ⟨hc0, hc3, hlen, hci, hc32⟩ := ConLecheX86.F2.Prove.F7.Whnf.live_facts hok hcur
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
  have hBw : WrOK y.B (4 * x.img.us.length) := hacc.1.2.1
  have hcurN : (BitVec.ofNat 64 cur).toNat = cur := by simp only [BitVec.toNat_ofNat]; omega
  have hkkN : (BitVec.ofNat 64 kk).toNat = kk := by simp only [BitVec.toNat_ofNat]; omega
  have hhhN : (BitVec.ofNat 64 hh).toNat = hh := by simp only [BitVec.toNat_ofNat]; omega
  have hbh0 : (BitVec.ofNat 64 hh).toNat < x.img.us.length := by rw [hhhN]; omega
  have hbh2 : (BitVec.ofNat 64 hh).toNat + 2 < x.img.us.length := by rw [hhhN]; omega
  have htag' : fld (hdrAt x.img.us (BitVec.ofNat 64 hh).toNat) 0 8 = tagOf (.e hv) := by
    rw [hhhN]; exact htag
  xrun hk
  rotate_left 5
  ·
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
  have hef : ∀ (s2 : MachineData) (φ' : Nat) (ci : CInfoH), φ' ≤ φ → y.fe.findV σ.store cn = some ci →
      CRecAt x.env ci s2.regs.rax.toBitVec s2.regs.rdx.toBitVec →
      s2.regs.rbx = UInt64.ofBitVec (BitVec.ofNat 64 cur) → s2.regs.rsp = UInt64.ofBitVec (pk t P) →
      s2.regs.rbp = UInt64.ofBitVec (fb t) → s2.regs.r12 = s.regs.r12 → s2.regs.r13 = s.regs.r13 →
      s2.regs.r14 = UInt64.ofBitVec y.S → s2.regs.r15 = UInt64.ofBitVec y.B → s2.df = false →
      ExitS (fun a s' => Runs a s' ((cuts W K L (f + 1) y R ra t).Tgt
          ((whnfCoreC (KView.withEnv W) K (f + 1)).Outcome 0 y R ra t) n0))
        (Kraken.Labels.label! "whnf_core__ef_a_k") s2
        (SepProp.Satisfies (KAt (KView.withEnv W) y x φ' emp (pk t P)
          (Fr ra t y.a.d y.a.f { l with w16 := BitVec.ofNat 64 kk, w32 := BitVec.ofNat 64 hh } P ∗ R))) := by
    intro s2 φ' ci hφ' hfind hfa hbx2 hsp2 hbp2 h122 h132 h142 h152 hdf2
    refine exit_runs (fun m0 hm0 => ?_)
    xgoto hk hm0
    refine wpS_subst
      { s2 with
          regs := { s2.regs with
            rbx := UInt64.ofBitVec (BitVec.ofNat 64 cur), rsp := UInt64.ofBitVec (pk t P), rbp := UInt64.ofBitVec (fb t),
            r12 := s.regs.r12, r13 := s.regs.r13, r14 := UInt64.ofBitVec y.S, r15 := UInt64.ofBitVec y.B }
          df := false }
      (by rw [← hbx2, ← hsp2, ← hbp2, ← h122, ← h132, ← h142, ← h152, ← hdf2]) ?_
    obtain ⟨base, ws, lim, o, ob, Rest, hrax, hob, hrdx, hcrec, hlim, hbw, hrd, hsplit⟩ :=
      crec_split3 y.S hrep.2.2.1.1 hacc.2.2.1 hfa
    refine wpS_set_rax_rdx (a := base + ob * 8#64) (d := base) hrax hrdx ?_
    simp only [KAt, KCells, StoreCells2, Fr, LocCells]
    rw [show (KView.withEnv W).envCells y.S y.B x.env = EnvCells y.S x.env from rfl, hsplit]
    have hol : o + 6 ≤ lim := hcrec.1
    have hob8 : (ob * 8#64).toNat / 8 = o := by
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
    have hbh3 : (BitVec.ofNat 64 hh).toNat + 3 < x.img.us.length := by rw [hhhN]; omega
    xrun hk
    rotate_left
    ·
      rename_i hk6
      rw [hob8] at hk6
      xcut (.finish σ x φ' P cur)
      · refine ⟨f, com_re hcom ?_ ?_ ?_ ?_ ?_ ?_ ?_ hφ'
          (hmod.trans (app_done hvc hfn hhv rfl (stuck_norec hhv ?_))) hrep (KGeom.refl _)
          (Store.Ext.refl _) (fun _ _ _ => rfl) hpl, zx32 hcurN hc32, hcur⟩
        all_goals first | rfl | exact hkept | exact hdf | exact UInt64.toBitVec_inj.mp h14'.symm | exact UInt64.toBitVec_inj.mp h15'.symm | skip
        intro cv mI rP isK rules h; rw [hfind] at h; cases h
        exact r3_kind_ne hcrec hk6 cv mI rP isK rules rfl
      · refine ⟨{ l with w16 := BitVec.ofNat 64 kk, w32 := BitVec.ofNat 64 hh }, ?_⟩
        simp only [KAt, Fr, LocCells, KCells, StoreCells2] at hm ⊢
        rw [show (KView.withEnv W).envCells y.S y.B x.env = EnvCells y.S x.env from rfl, hsplit]
        xsep hm
      · simp only [fuelOf, rank]
        exact app_k_meas (by omega) (by first | exact Nat.le_refl _ | exact Nat.pow_le_pow_right (by decide) (by decide)) hn0
    rename_i hk6
    rw [hob8] at hk6
    obtain ⟨cv, mI, rP, isK, rules, rfl⟩ := kind_rec hcrec (r3_kind_eq hk6)
    obtain ⟨-, hcn, ⟨hpl1, hpl2, -⟩, -, ⟨-, -, hmI, hrP, -⟩⟩ := hcrec
    have hrsi : BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 1) 0#64 >>> 32)) =
        BitVec.ofNat 64 (fld (ws.getD (o + 1) 0#64) 32 32) := by rw [r3_hi32, hob]
    have hrcx : BitVec.setWidth 64 (x.img.us.getD ((BitVec.ofNat 64 hh).toNat + 3) 0#32) =
        BitVec.ofNat 64 us := by
      apply BitVec.eq_of_toNat_eq
      rw [hhhN, unit_val husu hus32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine wpS_set_rcx hrcx ?_
    refine wpS_set_rsi hrsi ?_
    have hpw : fld (ws.getD (o + 1) 0#64) 32 32 < ws.length := by
      have h' : fld (ws.getD (o + 1) 0#64) 32 32 + listWords cv.lps.length ≤ lim := hpl1
      simp only [listWords] at h'; omega
    have hus64 : (BitVec.ofNat 64 us).toNat = us := by simp only [BitVec.toNat_ofNat]; omega
    have hp64 : (BitVec.ofNat 64 (fld (ws.getD (o + 1) 0#64) 32 32)).toNat = fld (ws.getD (o + 1) 0#64) 32 32 := by
      simp only [BitVec.toNat_ofNat]; omega
    simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    have hS4 : WrOK y.S 4096 := hacc.1.1
    have hLl := ls_len_lt hok hL
    have hlps' : fld (ws.getD (fld (ws.getD (o + 1) 0#64) 32 32) 0#64) 0 32 = cv.lps.length := hpl2
    have hlpsl : cv.lps.length < 2 ^ 32 := by
      rw [← hlps']; simp only [ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one]; omega
    have hlps : BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (fld (ws.getD (o + 1) 0#64) 32 32) 0#64)) =
        BitVec.ofNat 64 cv.lps.length := by rw [r3_lo32', hlps']
    have hmI' : fld (ws.getD (o + 3) 0#64) 0 32 = mI := hmI
    have hmI32 : mI < 2 ^ 32 := by rw [← hmI']; simp only [ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one]; omega
    have hmI1 : BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 3) 0#64)) + 1#64 = BitVec.ofNat 64 (mI + 1) := by
      rw [r3_lo32', hmI']; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hbus : (BitVec.ofNat 64 us).toNat + 8 / 4 + 1 < x.img.us.length := by rw [hus64]; omega
    have hix_p : (BitVec.ofNat 64 (fld (ws.getD (o + 1) 0#64) 32 32) * 8#64).toNat / 8 =
        fld (ws.getD (o + 1) 0#64) 32 32 := by
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
    have hix24 : (ob * 8#64 + 24#64).toNat / 8 = o + 3 := by
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
    have hLv : u64At x.img.us ((BitVec.ofNat 64 us).toNat + 8 / 4) = BitVec.ofNat 64 Ls.length := by
      rw [hus64]; exact hLw
    have hLv2 : x.img.us.getD ((BitVec.ofNat 64 us).toNat + 2 + 1) 0#32 ++
        x.img.us.getD ((BitVec.ofNat 64 us).toNat + 2) 0#32 = BitVec.ofNat 64 Ls.length := hLv
    have hlsl : σ.store.lsLen? us = some Ls.length := by simp only [Store.lsLen?, hL, Option.map_some]
    bv_hideK
    xstep 2
    all_goals bv_showK
    first | rw [hLv, hix_p, hlps] | rw [hLv2, hix_p, hlps]
    xrunH hk stops ["whnf_core__wm2f0l"]
    ·
      xend
      exact rmC.out_end (KView.withEnv W) ConLecheX86.Prove.Exit.GiveUp.exhausted
        (UInt64.toBitVec_inj.mp hS14.symm) (UInt64.toBitVec_inj.mp hB15.symm) rfl hkept (r3_end_any hm (by xent))
    · xend
      exact rmC.out_end (KView.withEnv W) ConLecheX86.Prove.Exit.GiveUp.exhausted
        (UInt64.toBitVec_inj.mp hS14.symm) (UInt64.toBitVec_inj.mp hB15.symm) rfl hkept (r3_end_any hm (by xent))
    ·
      rename_i hlv
      have hne' := r3_ofNat_ne (by omega) (by omega) hlv
      xcut (.finish σ x φ' P cur)
      · refine ⟨f, com_re hcom ?_ ?_ ?_ ?_ ?_ ?_ ?_ hφ'
          (hmod.trans (app_done hvc hfn hhv rfl (stuck_nofit hhv hfind hlsl hnk ?_))) hrep (KGeom.refl _)
          (Store.Ext.refl _) (fun _ _ _ => rfl) hpl, zx32 hcurN hc32, hcur⟩
        all_goals first | rfl | exact hkept | exact hdf | exact UInt64.toBitVec_inj.mp h14'.symm | exact UInt64.toBitVec_inj.mp h15'.symm | skip
        exact fun h => hne' h.1
      · refine ⟨{ l with w16 := BitVec.ofNat 64 kk, w32 := BitVec.ofNat 64 hh }, ?_⟩
        simp only [KAt, Fr, LocCells, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell] at hm ⊢
        rw [show (KView.withEnv W).envCells y.S y.B x.env = EnvCells y.S x.env from rfl, hsplit]
        xsep hm
      · simp only [fuelOf, rank]
        exact app_k_meas (by omega) (by first | exact Nat.le_refl _ | exact Nat.pow_le_pow_right (by decide) (by decide)) hn0
    ·
      rename_i hlv hult
      rw [hix24, hmI1] at hult
      have hlt := r3_ult_true (by omega) (by omega) hult
      xcut (.finish σ x φ' P cur)
      · refine ⟨f, com_re hcom ?_ ?_ ?_ ?_ ?_ ?_ ?_ hφ'
          (hmod.trans (app_done hvc hfn hhv rfl (stuck_nofit hhv hfind hlsl hnk ?_))) hrep (KGeom.refl _)
          (Store.Ext.refl _) (fun _ _ _ => rfl) hpl, zx32 hcurN hc32, hcur⟩
        all_goals first | rfl | exact hkept | exact hdf | exact UInt64.toBitVec_inj.mp h14'.symm | exact UInt64.toBitVec_inj.mp h15'.symm | skip
        exact fun h => by omega
      · refine ⟨{ l with w16 := BitVec.ofNat 64 kk, w32 := BitVec.ofNat 64 hh }, ?_⟩
        simp only [KAt, Fr, LocCells, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell] at hm ⊢
        rw [show (KView.withEnv W).envCells y.S y.B x.env = EnvCells y.S x.env from rfl, hsplit]
        xsep hm
      · simp only [fuelOf, rank]
        exact app_k_meas (by omega) (by first | exact Nat.le_refl _ | exact Nat.pow_le_pow_right (by decide) (by decide)) hn0
    rename_i hlv hult _ hlim0 hroom
    have hLeq := r3_ofNat_inj (by omega) (by omega) hlv
    rw [hix24, hmI1] at hult
    have hle := r3_ult_false (by omega) (by omega) hult
    have hm16 : (18446744073709551600#64 : BitVec 64) = BitVec.ofInt 64 (-16) := by decide
    have hbsz : BitVec.ofNat 64 kk * 4#64 + 15#64 &&& 18446744073709551600#64 = BitVec.ofNat 64 (bufSz kk) := by
      rw [hm16]; exact bufSz_bv (by omega) hkkN
    rw [hbsz] at hroom
    rw [hbsz, hix24, hmI1]
    have hpkl := (pk t P).isLt
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hlim0
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub, BitVec.toNat_ofNat] at hroom
    have hB4 := bufSz_ge kk
    have hBlt := bufSz_lt kk
    have hBm := bufSz_mod kk
    have hBroom : y.lo.toNat + cStackSlack + bufSz kk ≤ (pk t P).toNat := by omega
    have hbufN : (pk t P - BitVec.ofNat 64 (bufSz kk)).toNat = (pk t P).toNat - bufSz kk := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [r3_alloc_split (lo := y.lo) (r := pk t P) (B := bufSz kk) (k := kk) (by omega) hB4]
    have hwrB : WrOK (pk t P - BitVec.ofNat 64 (bufSz kk)) (4 * kk) := by
      refine harea.2.2.within ?_
      have := t.regs.rsp.toBitVec.isLt; have := y.lo.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hareaB : StackArea y.lo (pk t P - BitVec.ofNat 64 (bufSz kk) - 8#64) := by
      have := harea.below (n := 128 + 16 * P.length + bufSz kk) (by unfold cStackSlack at hBroom; omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (128 + 16 * P.length + bufSz kk) =
          pk t P - BitVec.ofNat 64 (bufSz kk) - 8#64 by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega] at this
    have hloB : y.lo.toNat + cStackSlack ≤ (pk t P - BitVec.ofNat 64 (bufSz kk)).toNat := by omega
    have halB : (pk t P - BitVec.ofNat 64 (bufSz kk)).toNat % 16 = 0 := by omega
    have hk1 : 1 ≤ kk := ConLecheX86.Prove.F7.WhnfCore.R4.numArgs_pos hvc hnk
    obtain ⟨k4, hb4⟩ := ConLecheX86.Hand.Prove.F7.WcFill.c4f_at hk
    refine ConLecheX86.Hand.Prove.F7.WcFill.fill_exit_rsp (KView.withEnv W) hb4 rfl y x σ φ' emp
      (Fr ra t y.a.d y.a.f
          { w16 := BitVec.ofNat 64 kk, w24 := BitVec.ofNat 64 (bufSz kk), w32 := BitVec.ofNat 64 hh,
            w40 := base + ob * 8#64, w48 := base, w56 := BitVec.ofNat 64 (mI + 1), w64 := BitVec.ofNat 64 us,
            w72 := l.w72 } P ∗
        memRegion (pk t P - BitVec.ofNat 64 (bufSz kk) + BitVec.ofNat 64 (4 * kk)) (bufSz kk - 4 * kk) ∗ R)
      cur (pk t P - BitVec.ofNat 64 (bufSz kk)) kk ?hmem3 rfl (zx32 hcurN hc32) rfl hkkN hk1 hnk (by omega)
      hwrB hrep hacc ?hret3
    case hmem3 =>
      simp only [KAt, KCells, StoreCells2, Fr, LocCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rw [show (KView.withEnv W).envCells y.S y.B x.env = EnvCells y.S x.env from rfl, hsplit]
      xent
    case hret3 =>
      intro s3 args hargs _
      simp only [ConLecheX86.Hand.Prove.F5.InlineLoops.fillOut]
      obtain ⟨hlen0, hlive0⟩ := appArgs_facts hok.wf cur [] args 0 kk hargs hnk
      have hlen : args.length = kk := by simpa using hlen0
      have hlive : ∀ a ∈ args, LiveE σ.store a := hlive0 (by simp)
      have h32 : ∀ a ∈ args, a < 2 ^ 32 := fun a ha =>
        (ConLecheX86.F2.Prove.F7.Whnf.live_facts hok (hlive a ha)).2.2.2.2
      have hcsl : (args.map (BitVec.ofNat 32)).length = kk := by rw [List.length_map, hlen]
      have hname : cv.name = cn := findV_name hrep.2.2.1.1 hfind
      have hxi : CRecAt x.env (.recInfo cv mI rP isK rules) (base + ob * 8#64) base := by
        rw [← hrax, ← hrdx]; exact hfa
      simp only [KAt, Fr, LocCells]
      xstep 6
      xcallKX2 (H.ir f hbelow) with
        (⟨y.S, y.B, y.fe, x, σ, φ', y.e, y.lo, y.lim,
          { R := base + ob * 8#64, base := base, us := us, cv := cv, mI := mI, rP := rP, isK := isK, rules := rules,
            buf := pk t P - BitVec.ofNat 64 (bufSz kk), cs := args.map (BitVec.ofNat 32), d := y.a.d }⟩ :
          KArgs (KView.withEnv W) IR) (frame := FI)
      case FI =>
        exact Fr ra t y.a.d y.a.f
          { w16 := BitVec.ofNat 64 kk, w24 := BitVec.ofNat 64 (bufSz kk), w32 := BitVec.ofNat 64 hh,
            w40 := base + ob * 8#64, w48 := base, w56 := BitVec.ofNat 64 (mI + 1), w64 := BitVec.ofNat 64 us,
            w72 := l.w72 } P ∗
          memRegion (pk t P - BitVec.ofNat 64 (bufSz kk) + BitVec.ofNat 64 (4 * kk)) (bufSz kk - 4 * kk) ∗ R
      case hmem =>
        simp only [KAt, Fr, LocCells, IR.xcells]
        xent
      case h14 => rfl
      case h15 => rfl
      case hregs =>
        refine ⟨rfl, rfl, hus64, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · show (BitVec.ofNat 64 kk).toNat = (List.map (BitVec.ofNat 32) args).length
          rw [hcsl]; exact hkkN
        · show (BitVec.ofNat 64 y.a.d).toNat = y.a.d
          simp only [BitVec.toNat_ofNat]; omega
        · show σ.store.lsLen? us = some cv.lps.length
          rw [hlsl, hLeq]
        · show mI + 1 ≤ (List.map (BitVec.ofNat 32) args).length
          rw [hcsl]; exact hle
        · show (pk t P - BitVec.ofNat 64 (bufSz kk)).toNat + 4 * (List.map (BitVec.ofNat 32) args).length < 2 ^ 64
          rw [hcsl]; omega
        · exact r3_cs_live hlive h32
        · show (pk t P - BitVec.ofNat 64 (bufSz kk)).toNat % 4 = 0
          omega
        · show (List.map (BitVec.ofNat 32) args).length < 2 ^ 32
          rw [hcsl]; omega
        · exact hrep.2.2.1.types.find hfind
        · exact hrep.2.2.1.2 cn _ hfind
        · exact (hrep.2.2.1.lives.find hfind).1
        · exact (hrep.2.2.1.lives.find hfind).2.2
      case hxi => exact hxi
      case hrep => exact hrep
      case hn => show φ' ≤ f; omega
      case htop => show φ' ≤ fuelTop; omega
      case hlo => exact hlo
      case hneed =>
        show y.lo.toNat + N.ni + 8 ≤ (pk t P - BitVec.ofNat 64 (bufSz kk)).toNat
        have := H.hni; unfold cStackSlack at this hloB; omega
      case hacc => exact hacc
      case hxacc =>
        show RdOK (pk t P - BitVec.ofNat 64 (bufSz kk)) (4 * (List.map (BitVec.ofNat 32) args).length)
        rw [hcsl]; exact RdOK.of_wr hwrB
      case harea => exact hareaB
      case hal => exact halB
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (rmC.out_end_of (KView.withEnv W) hg' (UInt64.toBitVec_inj.mp hS14.symm)
          (UInt64.toBitVec_inj.mp hB15.symm) hkept (r3_end_any hm' (by xent))))
      case hret =>
        intro s4 v σ2 x2 φ2 hrun hres hrep2 hgeo2 hext2 hφ2 hext2_pk
        simp only [afterCall]
        have hi : iotaRecHF2 y.fe y.e (K y.fe f y.e) y.a.d cn us cv mI rP isK rules args.toArray σ =
            .ok (v, σ2) := by
          have hc := r3_cs_args h32
          simp only [IR.args, hc] at hrun
          rw [hname] at hrun; exact hrun
        have hφ2' : φ2 ≤ φ' := hφ2
        have hext2' : σ.store.Ext σ2.store := hext2
        have hext2'_pk := hext2_pk
        have hgeo2' : KGeom (KView.withEnv W) x x2 := hgeo2
        have hlsl' : σ.store.lsLen? us = some cv.lps.length := by rw [hlsl, hLeq]
        cases v with
        | none =>
          refine wpS_ent3 (r3_kat_free (KView.withEnv W) _ x2 φ2 (r := pk t P) (B := bufSz kk) (k := kk)
            (args.map (BitVec.ofNat 32)) hcsl (by show y.lo.toNat + bufSz kk ≤ (pk t P).toNat; omega) hB4 _ R) ?_
          simp only [Fr, LocCells]
          have h0 : s4.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq hres
          refine wpS_set_rax h0 ?_
          xrunH hk
          xcut (.finish σ2 x2 φ2 P cur)
          · refine ⟨f, com_re hcom ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega)
              (hmod.trans (app_done hvc hfn hhv rfl (stuck_iota_none hhv hfind hlsl' hnk hle hargs hi))) hrep2
              hgeo2' hext2' hext2'_pk (fun p hp => (hpl p hp).ext hext2'), zx32 hcurN hc32, hcur.ext hext2'⟩
            all_goals first | rfl | exact hkept | exact hdf | exact UInt64.toBitVec_inj.mp h14'.symm | exact UInt64.toBitVec_inj.mp h15'.symm | skip
            show BitVec.ofNat 64 (bufSz kk) + (pk t P - BitVec.ofNat 64 (bufSz kk)) = pk t P
            rw [BitVec.add_comm, BitVec.sub_add_cancel]
          · refine ⟨
              { w16 := BitVec.ofNat 64 kk, w24 := BitVec.ofNat 64 (bufSz kk), w32 := BitVec.ofNat 64 hh,
                w40 := base + ob * 8#64, w48 := base, w56 := BitVec.ofNat 64 (mI + 1), w64 := BitVec.ofNat 64 us,
                w72 := l.w72 }, ?_⟩
            simp only [Fr, LocCells]
            xsep hm
          · simp only [fuelOf, rank]
            exact app_k_meas (by omega) (by first | exact Nat.le_refl _ | exact Nat.pow_le_pow_right (by decide) (by decide)) hn0
        | some e2 =>
          obtain ⟨hr1, hr2⟩ := hres
          obtain ⟨he0, -, -, -, he32⟩ := ConLecheX86.F2.Prove.F7.Whnf.live_facts hrep2.1 hr2
          have he64 : s4.regs.rax.toBitVec = BitVec.ofNat 64 e2 := bv_of_toNat hr1
          refine wpS_set_rax he64 ?_
          have he2N : (BitVec.ofNat 64 e2).toNat = e2 := by simp only [BitVec.toNat_ofNat]; omega
          simp only [KAt, Fr, LocCells]
          xrunH hk
          rotate_left
          · rename_i hz
            exfalso
            have hz' := congrArg BitVec.toNat hz
            simp only [BitVec.toNat_ofNat] at hz'
            omega
          wcallK2 H.mkn with
            (⟨y.S, y.B, y.fe, x2, σ2, φ2, y.e, y.lo, y.lim,
              { f := e2, base := pk t P - BitVec.ofNat 64 (bufSz kk), cs := args.map (BitVec.ofNat 32),
                i := mI + 1, j := kk }⟩ : KArgs (KView.withEnv W) MA) (frame := FM)
          case FM =>
            exact Fr ra t y.a.d y.a.f
              { w16 := BitVec.ofNat 64 kk, w24 := BitVec.ofNat 64 (bufSz kk), w32 := BitVec.ofNat 64 hh,
                w40 := base + ob * 8#64, w48 := base, w56 := BitVec.ofNat 64 (mI + 1), w64 := BitVec.ofNat 64 us,
                w72 := l.w72 } P ∗
              memRegion (pk t P - BitVec.ofNat 64 (bufSz kk) + BitVec.ofNat 64 (4 * kk)) (bufSz kk - 4 * kk) ∗ R
          case hmem =>
            simp only [KAt, Fr, LocCells, MA.xcells, IR.xcells]
            xent
          case h14 => rfl
          case h15 => rfl
          case hregs =>
            refine ⟨zx32 he2N he32, rfl, ?_, ?_, ?_, ?_, ?_, hr2, ?_⟩
            · show (BitVec.ofNat 64 (mI + 1)).toNat = mI + 1
              simp only [BitVec.toNat_ofNat]; omega
            · show (BitVec.ofNat 64 kk).toNat = kk
              exact hkkN
            · show mI + 1 ≤ kk
              omega
            · show kk ≤ (List.map (BitVec.ofNat 32) args).length
              omega
            · show (pk t P - BitVec.ofNat 64 (bufSz kk)).toNat + 4 * (List.map (BitVec.ofNat 32) args).length < 2 ^ 64
              rw [hcsl]; omega
            · exact r3_cs_live (fun a ha => (hlive a ha).ext hext2') h32
          case hrep => exact hrep2
          case hn => show φ2 ≤ fuelTop; omega
          case htop => show φ2 ≤ fuelTop; omega
          case hlo => exact hlo
          case hneed =>
            show y.lo.toNat + N.nm + 8 ≤ (pk t P - BitVec.ofNat 64 (bufSz kk)).toNat
            have := H.hnm; unfold cStackSlack at this hloB; omega
          case hacc => exact hacc.of_geom hgeo2'
          case hxacc =>
            show RdOK (pk t P - BitVec.ofNat 64 (bufSz kk)) (4 * (List.map (BitVec.ofNat 32) args).length)
            rw [hcsl]; exact RdOK.of_wr hwrB
          case harea => exact hareaB
          case hal => exact halB
          case hdf => first | rfl | exact hdf
          case hend =>
            intro ra' a' s' hg' hm'
            exact Runs.done (Or.inl (rmC.out_end_of (KView.withEnv W) hg' (UInt64.toBitVec_inj.mp hS14.symm)
              (UInt64.toBitVec_inj.mp hB15.symm) hkept (r3_end_any hm' (by xent))))
          case hret =>
            intro s5 r σ3 x3 φ3 hrun3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
            simp only [afterCall]
            obtain ⟨hr3, hl3⟩ := hres3
            obtain ⟨-, -, -, -, hr32⟩ := ConLecheX86.F2.Prove.F7.Whnf.live_facts hrep3.1 hl3
            have hm2 : Red.mkAppRangeF2 e2 args.toArray (mI + 1) args.toArray.size σ2 = .ok (r, σ3) := by
              have hc := r3_cs_args h32
              have hsz : args.toArray.size = kk := by
                rw [List.size_toArray]; rw [List.length_map] at hcsl; exact hcsl
              simp only [MA.args, hc] at hrun3
              rw [hsz]; exact hrun3
            have hφ3' : φ3 ≤ φ2 := hφ3
            have hext3' : σ2.store.Ext σ3.store := hext3
            have hext3'_pk := hext3_pk
            have hgeo3' : KGeom (KView.withEnv W) x2 x3 := hgeo3
            have hrN : (BitVec.ofNat 64 r).toNat = r := by simp only [BitVec.toNat_ofNat]; omega
            refine wpS_set_rax (bv_of_toNat hr3) ?_
            refine wpS_ent3 (r3_kat_free (KView.withEnv W) _ x3 φ3 (r := pk t P) (B := bufSz kk) (k := kk)
              (args.map (BitVec.ofNat 32)) hcsl (by show y.lo.toNat + bufSz kk ≤ (pk t P).toNat; omega) hB4 _ R) ?_
            simp only [Fr, LocCells]
            xrunH hk
            xcut (.loop σ3 x3 φ3 mf P r)
            · refine ⟨f, com_re hcom ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega)
                (hmod.trans (app_cont hvc hfn hhv rfl
                  (stuck_iota_some hhv hfind hlsl' hnk hle hargs hi hm2))) hrep3
                (hgeo2'.trans hgeo3') (hext2'.trans hext3')
                (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2' hext3' hext2'_pk hext3'_pk)
                (fun p hp => ((hpl p hp).ext hext2').ext hext3'), zx32 hrN hr32, hl3, by omega⟩
              all_goals first | rfl | exact hkept | exact hdf | exact UInt64.toBitVec_inj.mp h14'.symm | exact UInt64.toBitVec_inj.mp h15'.symm | skip
              show BitVec.ofNat 64 (bufSz kk) + (pk t P - BitVec.ofNat 64 (bufSz kk)) = pk t P
              rw [BitVec.add_comm, BitVec.sub_add_cancel]
            · refine ⟨
                { w16 := BitVec.ofNat 64 kk, w24 := BitVec.ofNat 64 (bufSz kk), w32 := BitVec.ofNat 64 hh,
                  w40 := base + ob * 8#64, w48 := base, w56 := BitVec.ofNat 64 (mI + 1),
                  w64 := BitVec.ofNat 64 us, w72 := l.w72 }, ?_⟩
              simp only [Fr, LocCells]
              xsep hm
            · simp only [fuelOf, rank]
              exact app_k_meas (by omega) (Nat.zero_le _) hn0
  have hSr : RdOK y.S 4096 := RdOK.of_wr hacc.1.1
  refine wpS_set_rdi (a := BitVec.ofNat 64 cn) (bv_of_toNat hrdi1) ?_
  rw [show (KView.withEnv W).envCells y.S y.B x.env = EnvCells y.S x.env from rfl]
  simp only [EnvCells]
  xrun hk stops ["whnf_core__ef_a_k"]
  rotate_left
  ·
    refine wpS_callEnvFind W (F := Fr ra t y.a.d y.a.f { l with w16 := BitVec.ofNat 64 kk, w32 := BitVec.ofNat 64 hh } P ∗ R)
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

/-- `Com` at a state whose frame registers and direction flag are those of a state where it holds. -/
theorem com_walk {n f : Nat} {y : KArgs (KView.withEnv W) HFD} {t : MachineData} {σ : RState}
    {x : KImg (KView.withEnv W)} {φ : Nat} {P : List Handle} {sp : BitVec 64} {rest : RM Handle}
    {s : MachineData} (hc : Com W K n f y t σ x φ P sp rest s) {s' : MachineData}
    (hsp : s'.regs.rsp = s.regs.rsp) (hbp : s'.regs.rbp = s.regs.rbp) (h12 : s'.regs.r12 = s.regs.r12)
    (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = s.df) :
    Com W K n f y t σ x φ P sp rest s' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, c1, c2, c3, c4, c5, c6, c7, c8,
    c9, c10, c11⟩ := hc
  exact ⟨a1, a2, a3, a4, a5, a6, a7, by rw [hsp]; exact b1, by rw [hbp]; exact b2, by rw [h12]; exact b3,
    by rw [h14]; exact b4, by rw [h15]; exact b5, by rw [hdf]; exact b6, b7, b8, b9, b10, b11, c1, c2, c3, c4, c5, c6,
    c7, c8, c9, c10, c11⟩

set_option maxHeartbeats 4000000 in
/-- **The walk from `whnf_core__app_sl`** (`spine_len`'s loop inline): the frame built, `rdx` = the current node `c`,
an application node, `rax` = the count `n` of arguments passed, `n + c ≤ cur`; the count and the head of `c` with `n`
give those of `cur`. The odd exit `whnf_core__app_sl_one` counts the last argument; both exits go on at
`whnf_core__app_k` (`app_k`). Every cut it reaches has a measure below `n0`. -/
theorem app_sl {k : Nat} (hk : XInfixAt code k) {N : Needs} (H : Hyp W K L N) (f : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K (f + 1)) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ mf : Nat) (P : List Handle) (cur : Handle)
    (hd : y.a.d < 2 ^ 64) (n0 : Nat) (hn0 : φ * 2 ^ 66 + 2 ^ 65 < n0) (l : Loc) (hφm : φ ≤ mf) (a0 b0 : Handle)
    (hvc : σ.store.viewE? cur = some (.app a0 b0)) (c n : Nat) (s : MachineData)
    (hcom : Com W K (f + 1) f y t σ x φ P (pk t P) (ML W K L f y (mf + 1) P cur) s)
    (hbx : s.regs.rbx.toBitVec.toNat = cur)
    (hdx : s.regs.rdx.toBitVec.toNat = c) (hax : s.regs.rax.toBitVec.toNat = n)
    (hnum : Red.numArgsS σ.store cur 0 = Red.numArgsS σ.store c n)
    (hfn : Red.appFnS σ.store cur = Red.appFnS σ.store c)
    (hcv : ∃ a b, σ.store.viewE? c = some (.app a b)) (hbd : n + c ≤ cur) :
    ExitS (fun a s' => Runs a s' ((cuts W K L (f + 1) y R ra t).Tgt
        ((whnfCoreC (KView.withEnv W) K (f + 1)).Outcome 0 y R ra t) n0))
      (Kraken.Labels.label! "whnf_core__app_sl") s
      (SepProp.Satisfies (KAt (KView.withEnv W) y x φ emp (pk t P) (Fr ra t y.a.d y.a.f l P ∗ R))) := by
  induction c using Nat.strongRecOn generalizing n s with
  | _ c ih =>
  obtain ⟨fc, ac, hv⟩ := hcv
  have hcom0 := hcom
  obtain ⟨-, hB15, -, -, -, -, -, -, -, -, -, h15, -, -, -, -, -, -, -, -, -, -, -, hrep, -, -, hacc, -, -⟩ := hcom0
  have hok := hrep.1
  have hcurL : LiveE σ.store cur := by rw [LiveE, hvc]; rfl
  obtain ⟨-, -, -, -, hc32⟩ := ConLecheX86.F2.Prove.F7.Whnf.live_facts hok hcurL
  obtain ⟨-, ⟨hu1, hu2⟩, h1, h2, h32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  obtain ⟨hf, ha, hlf, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  obtain ⟨htagf, hflf, hf1, hf2, hf32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvf
  have hu1' : x.img.us.getD (c + 1) 0#32 = BitVec.ofNat 32 fc := hu1
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15, hB15]
  refine exit_runs (fun m0 hm0 => ?_)
  simp only [KAt, KCells, StoreCells2, Fr, LocCells] at hm0
  xgoto hk hm0
  refine wpS_subst { s with regs := { s.regs with r15 := UInt64.ofBitVec y.B } } (by rw [← h15']) ?_
  have hr15 : UInt64.ofBitVec y.B = s.regs.r15 := UInt64.toBitVec_inj.mp (by rw [h15'])
  have hdx' : s.regs.rdx.toBitVec.toNat + 1 < x.img.us.length := by omega
  have hBw : WrOK y.B (4 * x.img.us.length) := hacc.1.2.1
  have hB1 : RdOK y.B (4 * x.img.us.length) := RdOK.of_wr hBw
  xrun hk stops ["whnf_core__app_sl", "whnf_core__app_k"]
  have hfv : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat = fc := by
    rw [hdx, hu1']; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by omega)
  have hb1 : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1 <
      x.img.us.length := by omega
  xrun hk stops ["whnf_core__app_sl", "whnf_core__app_k"]
  ·
    have hb : BitVec.setWidth 8 (x.img.us.getD
        (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat 0#32) = 5#8 := by
      assumption
    rw [hfv] at hb
    obtain ⟨f', a', rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htagf hb
    obtain ⟨hw1, -⟩ := hflf
    have hw1' : x.img.us.getD (fc + 1) 0#32 = BitVec.ofNat 32 f' := hw1
    obtain ⟨hf', -, hlf', -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hvf
    obtain ⟨vf', hvf'⟩ := Option.isSome_iff_exists.mp hlf'
    obtain ⟨htagf', -, -, hf'2, hf'32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvf'
    have hf'v : (BitVec.setWidth 64 (x.img.us.getD
        ((BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1) 0#32)).toNat = f' := by
      rw [hfv, hw1']; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by omega)
    have hb2 : (BitVec.setWidth 64 (x.img.us.getD
        ((BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1) 0#32)).toNat <
        x.img.us.length := by omega
    xrun hk stops ["whnf_core__app_sl", "whnf_core__app_k"]
    ·
      have hb' : BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD
          ((BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1)
            0#32)).toNat 0#32) = 5#8 := by
        assumption
      rw [hf'v] at hb'
      obtain ⟨f'', a'', rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htagf' hb'
      refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq (fun m hm => ?hmem)
        (ih f' (Nat.lt_trans hf' hf) (n + 1 + 1) _ ?hc ?hbx ?hdx ?hax ?hnum ?hfn ⟨f'', a'', hvf'⟩ ?hbd)
      case hc => exact com_walk W K hcom rfl rfl rfl rfl hr15 rfl
      case hbx => exact hbx
      case hdx => exact hf'v
      case hax =>
        show (s.regs.rax.toBitVec + 2#64).toNat = n + 1 + 1
        rw [BitVec.toNat_add, hax, BitVec.toNat_ofNat]
        omega
      case hnum => rw [hnum, ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hvf hf']
      case hfn => rw [hfn, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hvf hf']
      case hbd => omega
      case hmem => first | exact hm | (simp only [KAt, KCells, StoreCells2, Fr, LocCells] at hm ⊢; first | exact hm | xsep hm)
    ·
      have hb' : (BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD
          ((BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1)
            0#32)).toNat 0#32) == 5#8) = false := by
        assumption
      rw [hf'v] at hb'
      have hna := ConLecheX86.F2.Prove.F5.Spine.not_app_of_tag htagf' hb'
      refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq (fun m hm => ?hmem)
        (app_k W K L hk H f hbelow y R ra t σ x φ mf P cur hd n0 hn0 l _ ?hc ?hbx hφm a0 b0 hvc (n + 1 + 1) f'
          ?hnk ?hfh ?hrax ?hrdx)
      case hc => exact com_walk W K hcom rfl rfl rfl rfl hr15 rfl
      case hbx => exact hbx
      case hnk =>
        rw [hnum, ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hvf hf',
          ConLecheX86.F2.Prove.F5.Spine.numArgsS_other hvf' hna]
      case hfh =>
        rw [hfn, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hvf hf',
          ConLecheX86.F2.Prove.F5.Spine.appFnS_other hvf' hna]
      case hrax =>
        show (s.regs.rax.toBitVec + 2#64).toNat = n + 1 + 1
        rw [BitVec.toNat_add, hax, BitVec.toNat_ofNat]
        omega
      case hrdx => exact hf'v
      case hmem => first | exact hm | (simp only [KAt, KCells, StoreCells2, Fr, LocCells] at hm ⊢; first | exact hm | xsep hm)
  ·
    have hb : (BitVec.setWidth 8 (x.img.us.getD
        (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat 0#32) == 5#8) =
        false := by
      assumption
    rw [hfv] at hb
    have hna := ConLecheX86.F2.Prove.F5.Spine.not_app_of_tag htagf hb
    refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq (fun m hm => ?hmem)
      (app_k W K L hk H f hbelow y R ra t σ x φ mf P cur hd n0 hn0 l _ ?hc ?hbx hφm a0 b0 hvc (n + 1) fc
        ?hnk ?hfh ?hrax ?hrdx)
    case hc => exact com_walk W K hcom rfl rfl rfl rfl hr15 rfl
    case hbx => exact hbx
    case hnk => rw [hnum, ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.numArgsS_other hvf hna]
    case hfh => rw [hfn, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appFnS_other hvf hna]
    case hrax =>
      show (s.regs.rax.toBitVec + 1#64).toNat = n + 1
      rw [BitVec.toNat_add, hax, BitVec.toNat_ofNat]
      omega
    case hrdx => exact hfv
    case hmem => first | exact hm | (simp only [KAt, KCells, StoreCells2, Fr, LocCells] at hm ⊢; first | exact hm | xsep hm)

set_option maxHeartbeats 4000000 in
/-- The application arm: `spine_len`'s loop inline (`whnf_core__app`, then `app_sl` from `whnf_core__app_sl`), then
`app_k`: a stuck head: `env_find`, the tests, buffer A, the fill loop, `iota_rec`, `mk_app_n`; else `whnf_core__ns`. -/
theorem r_app {k : Nat} (hk : XInfixAt code k) {N : Needs} (H : Hyp W K L N) (n : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K n) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ mf : Nat) (P : List Handle) (cur : Handle)
    (hd : y.a.d < 2 ^ 64) :
    Reg W K L n y R ra t (.app σ x φ mf P cur) := by
  xenterR3 hk
  obtain ⟨f, hcom, hbx, hφm, a0, b0, hvc⟩ := hpre
  have hcom0 := hcom
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl, -, -, -, -, hrep, -, -, -, -, -⟩ := hcom0
  have hok := hrep.1
  have hcur : LiveE σ.store cur := by rw [LiveE, hvc]; rfl
  obtain ⟨-, -, -, -, hc32⟩ := ConLecheX86.F2.Prove.F7.Whnf.live_facts hok hcur
  xrun hk stops ["whnf_core__app_sl"]
  refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq (fun m hm => ?hmem)
    (app_sl W K L hk H f hbelow y R ra t σ x φ mf P cur hd _ ?hn0 l hφm a0 b0 hvc cur 0 _ ?hc ?hbx ?hdx ?hax rfl rfl
      ⟨a0, b0, hvc⟩ (by omega))
  case hc => exact com_walk W K hcom rfl rfl rfl rfl rfl rfl
  case hbx => exact hbx
  case hn0 => simp only [fuelOf, rank]; omega
  case hdx =>
    show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat = cur
    simp only [BitVec.toNat_setWidth, hbx]; omega
  case hax => simp
  case hmem =>
    simp only [KAt, KCells, StoreCells2, Fr, LocCells] at hm ⊢
    xsep hm

end ConLecheX86.F2.Prove.F7.WhnfCore
