import ConLecheX86.Hand.Prove.F7.WcFaMem
import ConLecheX86.Hand.Prove.F7.WcFaNp
import ConLecheX86.F2.Prove.F7.WcR3Aux
import ConLecheX86.F2.Prove.F7.WcLoopAux

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLeche

namespace ConLecheX86.Hand.Prove.F7.WcSlow

open ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.WhnfCore
open ConLecheX86.Prove.F7 (HFD TowerCell cStackSlack fuelTop)
open ConLecheX86.Prove.F7.WhnfCore (Needs)
open ConLecheX86.Hand.Prove.F7.WcFast (FaMem fuel_sub2)

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : WcL)

omit [XHost] in
/-- The measure of a cut `c ≤ 3` steps past the frame entry: below `n0`. -/
theorem meas_lt {a c n0 : Nat} (hc : c ≤ 3) (h : a * 2 ^ 66 + 2 ^ 65 + 3 < n0) : a * 2 ^ 66 + (2 ^ 65 + c) < n0 := by
  rw [Nat.add_assoc] at h
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.add_le_add_left hc _) _) h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **From `whnf_core__slow_proj`**: `i` (in `rdi`) a projection; below the limit word a give-up; else the frame,
with `d` from `rdx`, and the cut at the projection arm `whnf_core__proj`. -/
theorem slow_proj {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.code k) {N : Needs}
    (H : ConLecheX86.F2.Prove.F7.WhnfCore.Hyp W K L N) (hr4 : L.r = 4) {y : KArgs (KView.withEnv W) HFD} (hfull : y.a.f = false) (f : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K (f + 1)) (R : SepProp) (ra : Int64)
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
      (Kraken.Labels.label! "whnf_core__slow_proj") s (SepProp.Satisfies (FaMem W y R ra t)) := by
  rw [← ConLecheX86.F2.Prove.F7.WhnfCore.LoopAux.cutsS_eq W K L]
  refine exit_runs (fun m0 hm0 => ?_)
  xgoto hk hm0
  obtain ⟨sn, ix, pe, hvc⟩ := hvi
  have hok := hrep.1
  have hlive : ConLecheX86.Prove.F7.LiveE y.σ.store y.a.i := by
    rw [ConLecheX86.Prove.F7.LiveE, hvc]; rfl
  obtain ⟨hi0, hi3, hlen, hi, hi32⟩ := ConLecheX86.F2.Prove.F7.Whnf.live_facts hok hlive
  have htop' : y.φ < 2 ^ 64 := by unfold fuelTop at htop; lia
  have hfbt : ConLecheX86.Prove.F7.WhnfCore.fb t = t.regs.rsp.toBitVec - 120#64 := rfl
  have hdv : s.regs.rdx.toBitVec = BitVec.ofNat 64 y.a.d := by
    apply BitVec.eq_of_toNat_eq; rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd]
  have hcv : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) = BitVec.ofNat 64 y.a.f.toNat := by
    apply BitVec.eq_of_toNat_eq
    have : y.a.f.toNat < 2 := by cases y.a.f <;> decide
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hsi]
    lia
  have h56 : y.S + 56#64 = t.regs.r14.toBitVec + 56#64 := by rw [hS14]
  have h64 : y.S + 64#64 = t.regs.r14.toBitVec + 64#64 := by rw [hS14]
  have hSw : WrOK t.regs.r14.toBitVec 4096 := by rw [hS14]; exact hacc.1.1
  refine ConLecheX86.Prove.F7.WhnfCore.R3Aux.wpS_subst
    { s with regs := { s.regs with rsp := t.regs.rsp, r14 := t.regs.r14 } }
    (by rw [← hsp, ← hsaved.2.2.2.2.1]) ?_
  simp only [FaMem]
  xstep 3
  ·
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted rfl
      hsaved.2.2.2.2.2 hdf Kept.intro (ConLecheX86.Prove.F7.Whnf.end_any hm (by xent))
  rename_i hg
  have hlim : y.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
    simpa [BitVec.ult] using hg
  have hslack : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hslack
  have hfbN : (ConLecheX86.Prove.F7.WhnfCore.fb t).toNat = t.regs.rsp.toBitVec.toNat - 120 :=
    ConLecheX86.Prove.F7.WhnfCore.R1Aux.fb_toNat (by lia)
  rw [ConLecheX86.Prove.F7.WhnfCore.EntryAux.area_split120 (r := t.regs.rsp.toBitVec) hslack]
  xrun hk
  xcut (.proj y.σ y.x (y.φ - 2) 4611686018427387903 [] y.a.i)
  · refine ⟨f, ⟨hS14, hB15, hal, harea, hlo, hlim, htop, ?_, rfl, rfl, rfl, hsaved.2.2.2.2.2, hdf,
      Kept.intro, ?_, ?_, Nat.le_refl _, by simp only [List.length_nil]; lia, rfl, hn, by lia,
      fun _ _ _ => rfl, ?_, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hacc, by simp,
      fun _ => rfl⟩, ConLecheX86.Prove.F7.Whnf.zext32 hdi hi32, by unfold fuelTop at htop; lia, sn, ix, pe, hvc⟩
    · show t.regs.rsp.toBitVec - 120#64 = ConLecheX86.Prove.F7.WhnfCore.pk t []
      rw [ConLecheX86.Prove.F7.WhnfCore.pk_nil, hfbt]
    · rw [ConLecheX86.Prove.F7.WhnfCore.pk_nil, hfbN]; lia
    · rw [ConLecheX86.Prove.F7.WhnfCore.pk_nil, hfbN]; lia
    · show (K y.fe (f + 1) y.e).whnfCore y.a.f y.a.d y.a.i y.σ = _
      rw [H.hKC, start_at hr4 hvc (.inl hfull), ConLecheX86.Prove.F7.WhnfCore.fuel_succ]
  · show ∃ _, _
    have e104 : t.regs.rsp.toBitVec - 104#64 = (t.regs.rsp.toBitVec - 120#64) + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e112 : t.regs.rsp.toBitVec - 112#64 = (t.regs.rsp.toBitVec - 120#64) + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e40 : t.regs.rsp.toBitVec - 40#64 = (t.regs.rsp.toBitVec - 120#64) + 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e104, e112, e40, ConLecheX86.Hand.Prove.F7.WcFaNp.locs64] at hm
    simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hm
    obtain ⟨l, hl⟩ := ConLecheX86.Prove.F7.WhnfCore.R1Aux.sat_sepExists.1 hm
    refine ⟨l, SepProp.Satisfies.mono ?_ hl⟩
    rw [hr4]
    refine Entails.trans ?_ (SepProp.sepConj_mono_left (ConLecheX86.Hand.Prove.F7.WcFaNp.fr_start _ _ _ _ _))
    simp only [ConLecheX86.F2.Prove.F7.WhnfCore.Fr, ConLecheX86.Prove.F7.WhnfCore.Saved,
      ConLecheX86.Prove.F7.WhnfCore.PendAt, ConLecheX86.Prove.F7.WhnfCore.pk_nil, ConLecheX86.Prove.F7.KnotWords,
      ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, SepProp.emp_sepConj, SepProp.sepConj_emp]
    rw [ConLecheX86.F2.Prove.F7.Whnf.KCells_eq_at _ _ hB15, hfbt, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1,
      ← hsaved.2.2.2.1, h56, h64, fuel_sub2 hφ2 htop', ← hdv, ← hcv]
    xent
  · show (y.φ - 2) * 2 ^ 66 + (2 ^ 65 + 2) < n0
    exact meas_lt (by decide) hn0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **From `whnf_core__slow`**: `i` (in `rdi`) a let term or a loose bound variable (tag 8 or 1); below the limit
word a give-up; else the frame, with `d` from `rdx`, and the loop head's dispatch at `whnf_core__loop_t`: the cut
at the let arm `whnf_core__let`, or a give-up at `cl_decline`. -/
theorem slow {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.code k) {N : Needs}
    (H : ConLecheX86.F2.Prove.F7.WhnfCore.Hyp W K L N) (hr4 : L.r = 4) (f : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K (f + 1)) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (hd : y.a.d < 2 ^ 64)
    (hS14 : t.regs.r14.toBitVec = y.S) (hB15 : t.regs.r15.toBitVec = y.B)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (harea : StackArea y.lo t.regs.rsp.toBitVec)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (htop : y.φ ≤ fuelTop) (hn : y.φ ≤ f + 1) (hφ2 : 2 ≤ y.φ)
    (hrep : KRep (KView.withEnv W) y.fe y.x y.σ) (hacc : KAcc (KView.withEnv W) y.S y.B y.x)
    (ev : NodeE) (hv : y.σ.store.viewE? y.a.i = some ev) (htag : tagOf (.e ev) = 8 ∨ tagOf (.e ev) = 1)
    (s : MachineData)
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hdf : s.df = false)
    (hdi : s.regs.rdi.toBitVec.toNat = y.a.i) (hsi : s.regs.rsi.toBitVec.toNat = y.a.f.toNat)
    (hdx : s.regs.rdx.toBitVec.toNat = y.a.d)
    (n0 : Nat) (hn0 : (y.φ - 2) * 2 ^ 66 + 2 ^ 65 + 3 < n0) :
    ExitS (fun a s' => Runs a s' ((ConLecheX86.F2.Prove.F7.WhnfCore.cuts W K L (f + 1) y R ra t).Tgt
        ((whnfCoreC (KView.withEnv W) K (f + 1)).Outcome 0 y R ra t) n0))
      (Kraken.Labels.label! "whnf_core__slow") s (SepProp.Satisfies (FaMem W y R ra t)) := by
  rw [← ConLecheX86.F2.Prove.F7.WhnfCore.LoopAux.cutsS_eq W K L]
  refine exit_runs (fun m0 hm0 => ?_)
  xgoto hk hm0
  have hok := hrep.1
  have har := hok.arena
  have hlive : ConLecheX86.Prove.F7.LiveE y.σ.store y.a.i := by
    rw [ConLecheX86.Prove.F7.LiveE, hv]; rfl
  obtain ⟨hi0, hi3, hlen, hi, hi32⟩ := ConLecheX86.F2.Prove.F7.Whnf.live_facts hok hlive
  have htop' : y.φ < 2 ^ 64 := by unfold fuelTop at htop; lia
  have hfbt : ConLecheX86.Prove.F7.WhnfCore.fb t = t.regs.rsp.toBitVec - 120#64 := rfl
  have hdv : s.regs.rdx.toBitVec = BitVec.ofNat 64 y.a.d := by
    apply BitVec.eq_of_toNat_eq; rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd]
  have hcv : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) = BitVec.ofNat 64 y.a.f.toNat := by
    apply BitVec.eq_of_toNat_eq
    have : y.a.f.toNat < 2 := by cases y.a.f <;> decide
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hsi]
    lia
  have hbx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = y.a.i :=
    ConLecheX86.Prove.F7.Whnf.zext32 hdi hi32
  have hbxl : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat < y.x.img.us.length := by
    rw [hbx]; lia
  have h56 : y.S + 56#64 = t.regs.r14.toBitVec + 56#64 := by rw [hS14]
  have h64 : y.S + 64#64 = t.regs.r14.toBitVec + 64#64 := by rw [hS14]
  have hSw : WrOK t.regs.r14.toBitVec 4096 := by rw [hS14]; exact hacc.1.1
  have hBw : RdOK t.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [hB15]; exact hacc.1.2.1
  refine ConLecheX86.Prove.F7.WhnfCore.R3Aux.wpS_subst
    { s with regs := { s.regs with rsp := t.regs.rsp, r14 := t.regs.r14, r15 := t.regs.r15 } }
    (by rw [← hsp, ← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]) ?_
  simp only [FaMem]
  xstep 3
  ·
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted rfl rfl hdf Kept.intro
      (ConLecheX86.Prove.F7.Whnf.end_any hm (by xent))
  rename_i hg
  have hlim : y.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
    simpa [BitVec.ult] using hg
  have hslack : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hslack
  have hfbN : (ConLecheX86.Prove.F7.WhnfCore.fb t).toNat = t.regs.rsp.toBitVec.toNat - 120 :=
    ConLecheX86.Prove.F7.WhnfCore.R1Aux.fb_toNat (by lia)
  rw [ConLecheX86.Prove.F7.WhnfCore.EntryAux.area_split120 (r := t.regs.rsp.toBitVec) hslack]
  xrun hk
  ·
    rename_i ht
    rw [hbx] at ht
    have := LoopAux.tag_eq har hv (by decide) ht
    lia
  ·
    rename_i ht
    rw [hbx] at ht
    have := LoopAux.tag_eq har hv (by decide) ht
    lia
  ·
    rename_i ht
    rw [hbx] at ht
    obtain ⟨ty, v, b, rfl⟩ := ConLecheX86.Prove.F7.WhnfCore.LoopAux.let_of_tag (LoopAux.tag_eq har hv (by decide) ht)
    xcut (.lett y.σ y.x (y.φ - 2) 4611686018427387903 [] y.a.i)
    · refine ⟨f, ⟨hS14, hB15, hal, harea, hlo, hlim, htop, ?_, rfl, rfl, rfl, rfl, hdf,
        Kept.intro, ?_, ?_, Nat.le_refl _, by simp only [List.length_nil]; lia, rfl, hn, by lia,
        fun _ _ _ => rfl, ?_, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hacc, by simp,
        fun _ => rfl⟩, hbx, by unfold fuelTop at htop; lia, ty, v, b, hv⟩
      · show t.regs.rsp.toBitVec - 120#64 = ConLecheX86.Prove.F7.WhnfCore.pk t []
        rw [ConLecheX86.Prove.F7.WhnfCore.pk_nil, hfbt]
      · rw [ConLecheX86.Prove.F7.WhnfCore.pk_nil, hfbN]; lia
      · rw [ConLecheX86.Prove.F7.WhnfCore.pk_nil, hfbN]; lia
      · show (K y.fe (f + 1) y.e).whnfCore y.a.f y.a.d y.a.i y.σ = _
        rw [H.hKC, start_at hr4 hv (.inr rfl), ConLecheX86.Prove.F7.WhnfCore.fuel_succ]
    · show ∃ _, _
      have e104 : t.regs.rsp.toBitVec - 104#64 = (t.regs.rsp.toBitVec - 120#64) + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e112 : t.regs.rsp.toBitVec - 112#64 = (t.regs.rsp.toBitVec - 120#64) + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e40 : t.regs.rsp.toBitVec - 40#64 = (t.regs.rsp.toBitVec - 120#64) + 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [e104, e112, e40, ConLecheX86.Hand.Prove.F7.WcFaNp.locs64] at hm
      simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hm
      obtain ⟨l, hl⟩ := ConLecheX86.Prove.F7.WhnfCore.R1Aux.sat_sepExists.1 hm
      refine ⟨l, SepProp.Satisfies.mono ?_ hl⟩
      rw [hr4]
      refine Entails.trans ?_ (SepProp.sepConj_mono_left (ConLecheX86.Hand.Prove.F7.WcFaNp.fr_start _ _ _ _ _))
      simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.WhnfCore.Fr,
        ConLecheX86.Prove.F7.WhnfCore.Saved, ConLecheX86.Prove.F7.WhnfCore.PendAt,
        ConLecheX86.Prove.F7.WhnfCore.pk_nil, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell,
        ConLecheX86.Prove.F7.FuelCell, SepProp.emp_sepConj, SepProp.sepConj_emp]
      rw [ConLecheX86.F2.Prove.F7.Whnf.KCells_eq_at _ _ hB15, hfbt, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1,
        ← hsaved.2.2.2.1, h56, h64, fuel_sub2 hφ2 htop', ← hdv, ← hcv]
      xent
    · show (y.φ - 2) * 2 ^ 66 + (2 ^ 65 + 3) < n0
      exact meas_lt (by decide) hn0
  ·
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.decline rfl rfl hdf Kept.intro
      (ConLecheX86.Prove.F7.Whnf.end_any hm (by xent))
  ·
    rename_i h5 h11 h8 h1
    rw [hbx] at h8 h1
    have := LoopAux.tag_ne har hv h8
    have := LoopAux.tag_ne har hv h1
    lia

end ConLecheX86.Hand.Prove.F7.WcSlow
