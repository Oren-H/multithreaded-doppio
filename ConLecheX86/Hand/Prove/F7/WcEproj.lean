import ConLecheX86.Hand.Prove.F7.WcFaMem
import ConLecheX86.Hand.Prove.F7.WcSlow
import ConLecheX86.Hand.Prove.F7.WcEprojL
import ConLecheX86.Hand.Prove.F7.WcSkip

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLeche

namespace ConLecheX86.Hand.Prove.F7.WcEproj

open ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.WhnfCore
open ConLecheX86.Prove.F7 (HFD TowerCell cStackSlack fuelTop)
open ConLecheX86.Prove.F7.WhnfCore (Needs)
open ConLecheX86.Hand.Prove.F7.WcFast (FaMem)

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : WcL)

/-- The light path's entry memory is the walk's. -/
theorem emem_eq (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) :
    EMem W y R ra t = FaMem W y R ra t := rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **From `whnf_core__eproj`**: `i` (in `rdi`) a projection; for `esi = 0` the slow frame entry
`whnf_core__slow_proj`; otherwise the stack test, the walk to the head of the projected term, and the return of `i`
(a head the attempt cannot reduce) or the attempt at `whnf_core__eps_try`. -/
theorem eproj {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.code k) {N : Needs}
    (H : ConLecheX86.F2.Prove.F7.WhnfCore.Hyp W K L N) (hr4 : L.r = 4) (f : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K (f + 1)) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (hd : y.a.d < 2 ^ 64)
    (hS14 : t.regs.r14.toBitVec = y.S) (hB15 : t.regs.r15.toBitVec = y.B)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (harea : StackArea y.lo t.regs.rsp.toBitVec)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (htop : y.φ ≤ fuelTop) (hn : y.φ ≤ f + 1) (hφ2 : 2 ≤ y.φ)
    (hrep : KRep (KView.withEnv W) y.fe y.x y.σ) (hacc : KAcc (KView.withEnv W) y.S y.B y.x)
    (hvi : ∃ sn ix pe, y.σ.store.viewE? y.a.i = some (.proj sn ix pe))
    (s : MachineData)
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hdf : s.df = false)
    (hdi : s.regs.rdi.toBitVec.toNat = y.a.i) (hsi : s.regs.rsi.toBitVec.toNat = y.a.f.toNat)
    (hdx : s.regs.rdx.toBitVec.toNat = y.a.d)
    (n0 : Nat) (hn0 : (y.φ - 2) * 2 ^ 66 + 2 ^ 65 + 3 < n0) :
    ExitS (fun a s' => Runs a s' ((ConLecheX86.F2.Prove.F7.WhnfCore.cuts W K L (f + 1) y R ra t).Tgt
        ((whnfCoreC (KView.withEnv W) K (f + 1)).Outcome 0 y R ra t) n0))
      (Kraken.Labels.label! "whnf_core__eproj") s (SepProp.Satisfies (FaMem W y R ra t)) := by
  cases hfa : y.a.f with
  | true =>
    rw [← emem_eq, ← ConLecheX86.F2.Prove.F7.WhnfCore.LoopAux.cutsS_eq W K L]
    refine exit_runs (fun m0 hm0 => ?_)
    xgoto hk hm0
    obtain ⟨sn, ix, pe, hvc⟩ := hvi
    have hok := hrep.1
    have hlive : ConLecheX86.Prove.F7.LiveE y.σ.store y.a.i := by
      rw [ConLecheX86.Prove.F7.LiveE, hvc]; rfl
    obtain ⟨hi0, hi3, hlen, hi, hi32⟩ := ConLecheX86.F2.Prove.F7.Whnf.live_facts hok hlive
    have htop' : y.φ < 2 ^ 64 := by unfold fuelTop at htop; omega
    have hsi1 : s.regs.rsi.toBitVec.toNat = 1 := by rw [hsi, hfa]; rfl
    have hSw : WrOK t.regs.r14.toBitVec 4096 := by rw [hS14]; exact hacc.1.1
    have hBacc : RdOK t.regs.r15.toBitVec (4 * y.x.img.us.length) := hB15 ▸ hacc.1.2.1
    obtain ⟨hsnh, hpeh, hpel⟩ := ConLecheX86.Prove.F7.WhnfCore.proj_kids hok.wf hvc
    have hpe32 : pe < 2 ^ 32 := (Whnf.live_facts hok hpel).2.2.2.2
    have hsn32 : sn < 2 ^ 32 := Nat.lt_trans hsnh hi32
    have hF : u64At y.x.img.us (y.a.i + 2) = pack sn pe ∧ u64At y.x.img.us (y.a.i + 6) = BitVec.ofNat 64 ix :=
      fields_of hok hvc
    have hu3 : y.x.img.us.getD (y.a.i + 3) 0 = BitVec.ofNat 32 pe := (u64At_pack hF.1 hsn32 hpe32).2
    have h4 := node4_span hok hvc rfl
    refine ConLecheX86.Prove.F7.WhnfCore.R3Aux.wpS_subst
      { s with regs := { s.regs with rsp := t.regs.rsp, r14 := t.regs.r14, r15 := t.regs.r15 } }
      (by rw [← hsp, ← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]) ?_
    simp only [EMem]
    xstep 3
    ·
      rename_i hz
      exfalso
      have h1 := congrArg BitVec.toNat hz
      simp only [BitVec.toNat_setWidth, hsi1, BitVec.toNat_ofNat] at h1
      omega
    xstep 2
    ·
      xend
      exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted rfl
        rfl hdf Kept.intro (ConLecheX86.Prove.F7.Whnf.end_any hm (by xent))
    rename_i hg
    have hlim : y.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
      simpa [BitVec.ult] using hg
    have hra : RdOK t.regs.rsp.toBitVec 8 := by
      have h := (harea.guard (slack := 0) (by omega)).1
      simpa using h
    xrun hk stops ["whnf_core__eps_walk"]
    obtain ⟨hh, hfh, hlh⟩ := ConLecheX86.Hand.Prove.F7.WcSkip.fn_some hok.wf pe hpel
    refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq (fun m hm => SepProp.Satisfies.mono (by dsimp only; xent) hm)
      (ConLecheX86.Hand.Prove.F7.WcSkip.eps_walk
        (Q := ((t.regs.r14.toBitVec + 64#64) ↦₆₄ (BitVec.ofNat 64 y.φ - 2#64)) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
          ((t.regs.r14.toBitVec + 56#64) ↦₆₄ y.lim) ∗ Whnf.KRest (KView.withEnv W) y.S y.B y.x ∗ TowerCell y.S y.e ∗
          memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ R) hk hok hh pe _ ?_ hpel hfh hBacc
        (fun v fl dm hvx => ?_))
    · show (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat = pe
      rw [hdi]; exact unit_val hu3 hpe32
    refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq (M' := SepProp.Satisfies (EMem W y R ra t))
      (fun m hm => SepProp.Satisfies.mono (by dsimp only; simp only [EMem]; xent) hm) ?_
    obtain ⟨vh, hvh⟩ := Option.isSome_iff_exists.mp hlh
    obtain ⟨htag, hfld, hh2, hh3, hh32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvh
    have hb0 : v.toBitVec.toNat < y.x.img.us.length := by omega
    have hb2 : v.toBitVec.toNat + 2 < y.x.img.us.length := by omega
    refine exit_runs (fun m0 hm0 => ?_)
    xgoto hk hm0
    simp only [EMem, Whnf.KRest]
    rw [show (KView.withEnv W).envCells y.S y.B y.x.env = ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl]
    simp only [ConLecheX86.Prove.Env.EnvCells]
    rw [← hS14, ← fuel_sub2' hφ2 htop']
    have hI32 : v.toBitVec.toNat < 2 ^ 32 := by rw [hvx]; exact hh32
    xstep 1
    refine wpS_cmp (RdM.mem AddrEq.base_idx_disp
      (MemRd.of_words32_ix0_lowU (a := t.regs.r15.toBitVec) (idx := v.toBitVec) (us := y.x.img.us) (w := .W8)
        (BitVec.add_zero _) rfl (by xent) (by decide) hb0)
      (ConLecheX86.Hand.Prove.F7.WcFast.unit_acc (c := 0) hBacc hI32 hb0 (by decide) (by decide) (by decide))) OpRdM.imm ?_
    xstep 1
    all_goals try
      rw [ConLecheX86.F2.Prove.F7.WhnfCore.LoopAux.cutsS_eq W K L]
      refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq (M' := SepProp.Satisfies (EMem W y R ra t))
        (fun m hm => ?_)
        (eps_try W K L hk H hr4 f hbelow y R ra t hd hS14 hB15 hal harea hlo htop hn hφ2 hrep hacc ⟨sn, ix, pe, hvc⟩ _ ?_
          ?_ ?_ ?_ ?_ ?_ n0 hn0 hfa hlim)
      · refine SepProp.Satisfies.mono ?_ hm
        simp only [EMem, Whnf.KRest]
        rw [show (KView.withEnv W).envCells y.S y.B y.x.env = ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl]
        simp only [ConLecheX86.Prove.Env.EnvCells]
        rw [← hS14, ← fuel_sub2' hφ2 htop']
        xent
      all_goals first
        | rfl
        | exact ⟨hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1, rfl, rfl⟩
        | exact hdf
        | exact hdi
        | exact hsi
        | exact hdx
    rename_i h4c
    rw [hvx] at h4c
    have h4' : tagOf (.e vh) = 4 := by rw [← htag, ← ConLecheX86.F2.Prove.F5.Spine.tag_byte, h4c]; rfl
    obtain ⟨cn, us', rfl⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_const_tag h4'
    have hfld' : u64At y.x.img.us (hh + 2) = pack cn us' := hfld
    obtain ⟨vn, hvn⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.const_name' hok.wf hvh
    obtain ⟨Ls, hL⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.const_us hok.wf hvh
    obtain ⟨-, hus2, hus32⟩ := ConLecheX86.F2.Prove.F7.WhnfCore.R3Aux.ls_word hok hL
    obtain ⟨hcn2, hcn32⟩ := ConLecheX86.F2.Prove.F7.WhnfCore.R3Aux.node_lt hok hvn
    simp only [Handle] at hus32 hus2 hcn32 hcn2 hfld'
    obtain ⟨hcnu0, -⟩ := u64At_pack hfld' hcn32 hus32
    have hcnu : y.x.img.us.getD (hh + 2) 0#32 = BitVec.ofNat 32 cn := hcnu0
    have hcnv : (BitVec.setWidth 64 (y.x.img.us.getD (v.toBitVec.toNat + 2) 0#32)).toNat = cn := by
      rw [hvx, hcnu]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext hcn32
    have hnwl := ConLecheX86.F2.Prove.Env.name_word_lt_nat hok hvn
    have hb4 : (BitVec.setWidth 64 (y.x.img.us.getD (v.toBitVec.toNat + 2) 0#32)).toNat + 4 <
        y.x.img.us.length := by omega
    have hU32 : (BitVec.setWidth 64 (y.x.img.us.getD (v.toBitVec.toNat + 2) 0#32)).toNat < 2 ^ 32 := by
      rw [hcnv]; exact hcn32
    refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
      (MemRd.of_words32_ix (a := t.regs.r15.toBitVec) (idx := v.toBitVec) (vs := y.x.img.us) (c := 8)
        rfl rfl rfl (by decide) (by xent) hb2)
      (ConLecheX86.Hand.Prove.F7.WcFast.unit_acc hBacc hI32 hb2 (by decide) (by decide) (by decide)))) WrM.reg32 ?_
    xnorm
    refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
      (MemRd.of_words32_ix (a := t.regs.r15.toBitVec)
        (idx := BitVec.setWidth 64 (y.x.img.us.getD (v.toBitVec.toNat + 2) 0#32))
        (vs := y.x.img.us) (c := 16) rfl rfl rfl (by decide) (by xent) hb4)
      (ConLecheX86.Hand.Prove.F7.WcFast.unit_acc hBacc hU32 hb4 (by decide) (by decide) (by decide)))) WrM.reg32 ?_
    xnorm
    xstep 2
    all_goals try
      rw [ConLecheX86.F2.Prove.F7.WhnfCore.LoopAux.cutsS_eq W K L]
      refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq (M' := SepProp.Satisfies (EMem W y R ra t))
        (fun m hm => ?_)
        (eps_try W K L hk H hr4 f hbelow y R ra t hd hS14 hB15 hal harea hlo htop hn hφ2 hrep hacc ⟨sn, ix, pe, hvc⟩ _ ?_
          ?_ ?_ ?_ ?_ ?_ n0 hn0 hfa hlim)
      · refine SepProp.Satisfies.mono ?_ hm
        simp only [EMem, Whnf.KRest]
        rw [show (KView.withEnv W).envCells y.S y.B y.x.env = ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl]
        simp only [ConLecheX86.Prove.Env.EnvCells]
        rw [← hS14, ← fuel_sub2' hφ2 htop']
        xent
      all_goals first
        | rfl
        | exact ⟨hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1, rfl, rfl⟩
        | exact hdf
        | exact hdi
        | exact hsi
        | exact hdx
    rename_i hnz
    rw [hcnv] at hnz ⊢
    have hw0 : (y.x.img.us.getD (cn + 4) 0#32).toNat ≠ 0 := ConLecheX86.F2.Prove.Env.u32_ne_zero hnz
    have hnwv := ConLecheX86.F2.Prove.Env.nw_toNat y.x.img.us cn
    have hw : ConLecheX86.F2.Prove.Env.nw y.x.img.us cn ≠ 0 := by rw [hnwv]; exact hw0
    obtain ⟨c, hfind, hcrec⟩ := ConLecheX86.F2.Prove.Env.findV_P hrep.2.2.1.1 hvn hw
    have hol := hcrec.1
    have het := hrep.2.2.1.1.et_le
    have hgeoE := hrep.2.2.1.1.eb_geom
    have hS1 : RdOK t.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
    have hE1 : RdOK y.x.env.eb (8 * y.x.env.ews.length) := RdOK.of_wr hacc.2.2.1.1
    have hu32 := (y.x.img.us.getD (cn + 4) 0#32).isLt
    have hix : (BitVec.setWidth 64 (y.x.img.us.getD (cn + 4) 0#32) * 8#64).toNat / 8 =
        ConLecheX86.F2.Prove.Env.nw y.x.img.us cn := by
      rw [ConLecheX86.F2.Prove.Env.sw64_u32_mul8, BitVec.toNat_ofNat, hnwv]; omega
    xrun hk stops ["whnf_core__eps_try"]
    all_goals try
      rw [ConLecheX86.F2.Prove.F7.WhnfCore.LoopAux.cutsS_eq W K L]
      refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq (M' := SepProp.Satisfies (EMem W y R ra t))
        (fun m hm => ?_)
        (eps_try W K L hk H hr4 f hbelow y R ra t hd hS14 hB15 hal harea hlo htop hn hφ2 hrep hacc ⟨sn, ix, pe, hvc⟩ _ ?_
          ?_ ?_ ?_ ?_ ?_ n0 hn0 hfa hlim)
      · refine SepProp.Satisfies.mono ?_ hm
        simp only [EMem, Whnf.KRest]
        rw [show (KView.withEnv W).envCells y.S y.B y.x.env = ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl]
        simp only [ConLecheX86.Prove.Env.EnvCells]
        rw [← hS14, ← fuel_sub2' hφ2 htop']
        xent
      all_goals first
        | rfl
        | exact ⟨hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1, rfl, rfl⟩
        | exact hdf
        | exact hdi
        | exact hsi
        | exact hdx
    all_goals try
      xend
      exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted rfl
        rfl hdf Kept.intro (ConLecheX86.Prove.F7.Whnf.end_any hm (by xent))
    rename_i hk5 hk6 _ _
    rw [hix] at hk5 hk6
    have hφ4 : 2 ≤ y.φ - 2 := ConLecheX86.Hand.Prove.F7.WcSkip.fuel_ge2 (by assumption) (by omega)
    obtain ⟨f', hf'⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hnc : ∀ cv a b c', y.fe.findV y.σ.store cn ≠ some (.ctorInfo cv a b c') := by
      intro cv a b c' h
      rw [hfind] at h
      cases h
      exact ConLecheX86.Hand.Prove.F7.WcSkip.kind_ne_ctor hcrec hk5 cv a b c' rfl
    have hnr : ∀ cv mI rP isK rules, y.fe.findV y.σ.store cn ≠ some (.recInfo cv mI rP isK rules) := by
      intro cv mI rP isK rules h
      rw [hfind] at h
      cases h
      exact ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_kind_ne hcrec hk6 cv mI rP isK rules rfl
    obtain ⟨vp, hvpe⟩ := Option.isSome_iff_exists.1 hpel
    obtain ⟨hw1, hr1⟩ := ConLecheX86.Hand.Prove.F7.WcSkip.skip_model (L := L.at (ConLecheX86.Link.Head.coreTurns vp)) (fe := y.fe) (e := y.e)
      (k := K y.fe f' y.e) (d := y.a.d) (c := true) (m := 4611686018427387903) (sn := sn)
      (i := ix) hok.wf hpel hfh hvh ⟨Ls.length, by simp only [Store.lsLen?, hL, Option.map_some]⟩ hnr hnc
    have hw1' : (K y.fe f y.e).whnfCore true y.a.d pe y.σ = .ok (pe, y.σ) := by
      rw [hf', H.hKC, start_eq hvpe, ConLecheX86.Prove.F7.WhnfCore.fuel_succ]; exact hw1
    rw [ConLecheX86.Hand.Prove.F7.WcSkip.fuel_sub2 hφ4 (by omega)]
    xend
    refine ConLecheX86.F2.Prove.F7.rmC.out_ret _ y.a.i y.σ y.x (y.φ - 2 - 2) ?_ (by first | rfl | exact hdf)
      ⟨hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
      ⟨?_, ⟨ConLecheX86.Prove.F7.Whnf.zext32 hdi hi32, hlive⟩, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _,
        Store.Ext.refl _, by omega, fun _ _ _ => rfl⟩ ?_
    · rfl
    · show (K y.fe (f + 1) y.e).whnfCore y.a.f y.a.d y.a.i y.σ = _
      rw [H.hKC, start_eq hvc, ConLecheX86.Prove.F7.WhnfCore.fuel_succ, ProjAux.proj_cheap_none hvc hfa hw1' hr1, finH_nil]
      rfl
    · refine SepProp.Satisfies.mono (ConLecheX86.Prove.F7.Whnf.ret_cell (v := ra.toBitVec) ?_) hm
      rw [ConLecheX86.F2.Prove.F7.Whnf.KCells_eq_at _ _ hB15]
      simp only [ConLecheX86.F2.Prove.F7.Whnf.KRest, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell,
        ConLecheX86.Prove.F7.FuelCell]
      rw [show (KView.withEnv W).envCells y.S y.B y.x.env = ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl]
      simp only [ConLecheX86.Prove.Env.EnvCells]
      simp only [← hS14]
      xent
  | false =>
    have hsi0 : s.regs.rsi.toBitVec.toNat = 0 := by rw [hsi, hfa]; rfl
    rw [← ConLecheX86.F2.Prove.F7.WhnfCore.LoopAux.cutsS_eq W K L]
    refine exit_runs (fun m0 hm0 => ?_)
    xgoto hk hm0
    refine ConLecheX86.Prove.F7.WhnfCore.R3Aux.wpS_subst
      { s with regs := { s.regs with rsp := t.regs.rsp, r14 := t.regs.r14, r15 := t.regs.r15 } }
      (by rw [← hsp, ← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]) ?_
    simp only [FaMem]
    xstep 3
    ·
      rw [ConLecheX86.F2.Prove.F7.WhnfCore.LoopAux.cutsS_eq W K L]
      refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq (fun _ h => h)
        (ConLecheX86.Hand.Prove.F7.WcSlow.slow_proj W K L hk H hr4 (y := y) hfa f hbelow R ra t hd hS14 hB15 hal harea hlo htop
          hn hφ2 hrep hacc hvi _ ?_ ?_ ?_ ?_ ?_ ?_ n0 hn0)
      all_goals first
        | rfl
        | exact ⟨hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1, rfl, rfl⟩
        | exact hdf
        | exact hdi
        | exact hsi
        | exact hdx
    ·
      rename_i hnz
      exfalso
      have h0 : BitVec.setWidth 32 s.regs.rsi.toBitVec = 0#32 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, hsi0, BitVec.toNat_ofNat]
      simp [h0] at hnz

end ConLecheX86.Hand.Prove.F7.WcEproj
