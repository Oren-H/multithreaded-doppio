import ConLecheX86.F2.Prove.Kept.WcoreGet
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.Prove.F7.WcR4Aux

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open ConLecheX86.F2.Prove.Kept (SX smallU)

namespace ConLecheX86.F2.Prove.Kept.WcoreGet.InPlace

theorem exitS_mono {E : Int64 → MachineData → Prop} {a : Int64} {s : MachineData} {M M' : DataMem → Prop}
    (hM : ∀ m, M m → M' m) (h : ExitS E a s M') : ExitS E a s M :=
  fun m hm => h m (hM m hm)

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- **The probe loop at `whnf_core__ns_kw_probe`** (the site's copy of `kr_wcore_get__probe`, without the callee's
pushes): from the `d`-th slot of `h`'s chain, every run reaches the miss head with `rax = 0` and the plain read `0`,
or the hit head with `rax` the plain read, nonzero. -/
theorem probe_ns {T : MachineState → Prop} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.code k)
    (x : Args) (Q : SepProp) (s0 : MachineData)
    (hdi : s0.regs.rdi.toBitVec.toNat = x.h) (hh : x.h < 2 ^ 32) (hsok : SideOK x.t2)
    (hS : RdOK s0.regs.r14.toBitVec 4096) (hT : RdOK x.t2.base (8 * x.t2.slots.length))
    (hs : smallU x.us x.h = true)
    (hmiss : ∀ (va vc vd : UInt64) (fl : StatusFlags) (dm : DataMem), va.toBitVec.toNat = 0 → plain x = 0 →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__ns_kw_miss")
        { s0 with regs := { s0.regs with rax := va, rcx := vc, rdx := vd }, status := fl, dmem := dm }
        (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ Q)))
    (hhit : ∀ (va vc vd : UInt64) (fl : StatusFlags) (dm : DataMem), va.toBitVec.toNat = plain x → plain x ≠ 0 →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__ns_kw_hit")
        { s0 with regs := { s0.regs with rax := va, rcx := vc, rdx := vd }, status := fl, dmem := dm }
        (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ Q))) :
    ∀ (j d : Nat), (SX x.t2).n - d = j → ∀ (va vc vd : UInt64) (fl : StatusFlags) (dm : DataMem),
      vc.toBitVec = x.t2.base →
      va.toBitVec.toNat = 8 * (SX x.t2).walk ((SX x.t2).home x.h) d → d < (SX x.t2).n →
      (SX x.t2).findAux x.h ((SX x.t2).n - d) d = (SX x.t2).find x.h →
      (∀ e, e < d → (SX x.t2).slot ((SX x.t2).walk ((SX x.t2).home x.h) e) ≠ 0#64) →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__ns_kw_probe")
        { s0 with regs := { s0.regs with rax := va, rcx := vc, rdx := vd }, status := fl, dmem := dm }
        (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ Q)) := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
  intro d hj va vc vd fl dm hrcx hrax hd hfind hprev
  refine exit_runs (fun m0 hm0 => ?_)
  simp only [Cells, TowerCell, T2MCells, SideCells] at hm0
  rw [← hrcx] at hm0
  have hT' : RdOK vc.toBitVec (8 * x.t2.slots.length) := by rw [hrcx]; exact hT
  xgoto hk hm0
  have hwl' : (SX x.t2).walk ((SX x.t2).home x.h) d < (SX x.t2).n := XGet.XL.walk_lt _ _ _
  have hwl : (SX x.t2).walk ((SX x.t2).home x.h) d < x.t2.slots.length := by rw [hsok.len]; exact hwl'
  have hi : va.toBitVec.toNat / 8 = (SX x.t2).walk ((SX x.t2).home x.h) d := by omega
  have hnd : (SX x.t2).n - d = ((SX x.t2).n - (d + 1)) + 1 := by omega
  have hsl : x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 =
      (SX x.t2).slot ((SX x.t2).walk ((SX x.t2).home x.h) d) := by
    rw [hi]; rfl
  have hpow : (SX x.t2).n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hsok.lg_le
  xrun hk stops ["whnf_core__ns_kw_probe", "whnf_core__ns_kw_miss", "whnf_core__ns_kw_hit"]
  ·
    have hnz := XGet.XB.ne_of_beq0 (v := x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64) (by assumption)
    have hne := XGet.XB.lo32_of_ne hdi hh (by assumption)
    rw [hsl] at hnz hne
    have hd1 : d + 1 < (SX x.t2).n := by
      refine Nat.lt_of_not_le fun hc => ?_
      obtain ⟨de, hde, hz⟩ := SP.exists_empty hsok ((SX x.t2).home x.h)
      rcases Nat.lt_or_ge de d with h | h
      · exact hprev de h hz
      · have : de = d := by omega
        subst this; exact hnz hz
    refine exitS_mono (fun m hm => ?_)
      (ih ((SX x.t2).n - (d + 1)) (by omega) (d + 1) rfl _ _ _ _ _ hrcx ?_ hd1 ?_ ?_)
    · simp only [Cells, TowerCell, T2MCells, SideCells]
      rw [← hrcx]
      exact hm
    · show ((va.toBitVec + 8#64) &&& BitVec.ofNat 64 (((SX x.t2).n - 1) * 8)).toNat =
        8 * (SX x.t2).walk ((SX x.t2).home x.h) (d + 1)
      rw [XGet.XB.wrap8 (SX x.t2) hrax hwl' hsok.lg_le, XGet.XL.walk_succ]
    · rw [← hfind, hnd, XGet.XL.findAux_next (SX x.t2) hnz hne]
    · intro e he
      rcases Nat.lt_or_ge e d with h | h
      · exact hprev e h
      · have : e = d := by omega
        subst this; exact hnz
  ·
    have hz : (SX x.t2).slot ((SX x.t2).walk ((SX x.t2).home x.h) d) = 0#64 := by rw [← hsl]; assumption
    have hnone : (SX x.t2).find x.h = none := by rw [← hfind, hnd, XGet.XL.findAux_miss (SX x.t2) hz]
    refine exitS_mono (fun m hm => ?_) (hmiss _ _ _ _ _ ?_ ?_)
    · simp only [Cells, TowerCell, T2MCells, SideCells]
      rw [← hrcx]
      exact hm
    · rfl
    · rw [plain_small hs, SideGet.get_none hnone]
  ·
    have hnz := XGet.XB.ne_of_beq0 (v := x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64) (by assumption)
    have hl := XGet.XB.lo32_of_eq hdi hh (by assumption)
    rw [hsl] at hnz hl
    have hsome : (SX x.t2).find x.h = some ((SX x.t2).walk ((SX x.t2).home x.h) d) := by
      rw [← hfind, hnd, XGet.XL.findAux_hit (SX x.t2) hnz hl]
    have hv := SideGet.get_some hsome
    have hnz0 : (BitVec.setWidth 32 (x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 >>> 32) == 0#32) =
      false := by assumption
    have hval : (BitVec.setWidth 64 (BitVec.setWidth 32
        (x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 >>> 32))).toNat = plain x := by
      rw [plain_small hs, hv, ← SideGet.hi32_val, ← hsl, hi_val]
    have hne : plain x ≠ 0 := by
      rw [← hval]; intro h0
      have : BitVec.setWidth 32 (x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 >>> 32) = 0#32 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth] at h0
        rw [BitVec.toNat_zero]
        have := (BitVec.setWidth 32 (x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 >>> 32)).isLt
        omega
      rw [this] at hnz0; exact absurd hnz0 (by decide)
    refine exitS_mono (fun m hm => ?_) (hhit _ _ _ _ _ ?_ hne)
    · simp only [Cells, TowerCell, T2MCells, SideCells]
      rw [← hrcx]
      exact hm
    · exact hval
  ·
    have hnz := XGet.XB.ne_of_beq0 (v := x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64) (by assumption)
    have hl := XGet.XB.lo32_of_eq hdi hh (by assumption)
    rw [hsl] at hnz hl
    have hsome : (SX x.t2).find x.h = some ((SX x.t2).walk ((SX x.t2).home x.h) d) := by
      rw [← hfind, hnd, XGet.XL.findAux_hit (SX x.t2) hnz hl]
    have hv := SideGet.get_some hsome
    have hz0 : BitVec.setWidth 32 (x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 >>> 32) = 0#32 := by
      assumption
    have hval : (BitVec.setWidth 64 (BitVec.setWidth 32
        (x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 >>> 32))).toNat = plain x := by
      rw [plain_small hs, hv, ← SideGet.hi32_val, ← hsl, hi_val]
    refine exitS_mono (fun m hm => ?_) (hmiss _ _ _ _ _ ?_ ?_)
    · simp only [Cells, TowerCell, T2MCells, SideCells]
      rw [← hrcx]
      exact hm
    · show (BitVec.setWidth 64 (BitVec.setWidth 32
        (x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 >>> 32))).toNat = 0
      rw [hz0]; rfl
    · rw [← hval, hz0]; rfl

set_option maxHeartbeats 2000000 in
/-- **The T2M arm at `whnf_core__ns_kw_t2m`**: the home slot of `h` (`rax`) and T2M's base (`rcx`), then the
probe loop (`probe_ns`). -/
theorem t2m_ns {T : MachineState → Prop} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.code k)
    (x : Args) (Q : SepProp) (s0 : MachineData)
    (hdi : s0.regs.rdi.toBitVec.toNat = x.h) (hh : x.h < 2 ^ 32) (hsok : SideOK x.t2)
    (hS : RdOK s0.regs.r14.toBitVec 4096) (hT : RdOK x.t2.base (8 * x.t2.slots.length))
    (hs : smallU x.us x.h = true)
    (hmiss : ∀ (va vc vd : UInt64) (fl : StatusFlags) (dm : DataMem), va.toBitVec.toNat = 0 → plain x = 0 →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__ns_kw_miss")
        { s0 with regs := { s0.regs with rax := va, rcx := vc, rdx := vd }, status := fl, dmem := dm }
        (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ Q)))
    (hhit : ∀ (va vc vd : UInt64) (fl : StatusFlags) (dm : DataMem), va.toBitVec.toNat = plain x → plain x ≠ 0 →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__ns_kw_hit")
        { s0 with regs := { s0.regs with rax := va, rcx := vc, rdx := vd }, status := fl, dmem := dm }
        (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ Q))) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__ns_kw_t2m") s0
      (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ Q)) := by
  refine exit_runs (fun m0 hm0 => ?_)
  simp only [Cells, TowerCell, T2MCells, SideCells] at hm0
  xgoto hk hm0
  have hr0 := XGet.XB.rax0 (SX x.t2) hdi hsok.lg_pos hsok.lg_le
  have hf0 : (SX x.t2).findAux x.h ((SX x.t2).n - 0) 0 = (SX x.t2).find x.h := by rw [Nat.sub_zero]; rfl
  xrun hk stops ["whnf_core__ns_kw_probe"]
  refine exitS_mono (fun m hm => ?_)
    (probe_ns hk x Q s0 hdi hh hsok hS hT hs hmiss hhit _ 0 rfl _ _ _ _ _ rfl hr0 (Nat.two_pow_pos _) hf0
      (fun e he => absurd he (Nat.not_lt_zero e)))
  simp only [Cells, TowerCell, T2MCells, SideCells]
  exact hm

set_option maxHeartbeats 2000000 in
/-- **The miss head `whnf_core__ns_kw_miss`**: outside a phase (`S_OVL_N = 0`) on to the site's miss target `whnf_core__ns_go`;
inside one on to `whnf_core__ns_kw_call` (the call of `kr_wcore_get`). -/
theorem miss_ns {T : MachineState → Prop} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.code k)
    (x : Args) (Q : SepProp) (s0 : MachineData) (hS : RdOK s0.regs.r14.toBitVec 4096) (hn : x.n < 2 ^ 64)
    (hgo : ∀ (fl : StatusFlags) (dm : DataMem), x.n = 0 →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__ns_go") { s0 with status := fl, dmem := dm }
        (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ Q)))
    (hcall : ∀ (fl : StatusFlags) (dm : DataMem), x.n ≠ 0 →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__ns_kw_call")
        { s0 with status := fl, dmem := dm }
        (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ Q))) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__ns_kw_miss") s0
      (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ Q)) := by
  refine exit_runs (fun m0 hm0 => ?_)
  simp only [Cells, TowerCell, T2MCells, SideCells] at hm0
  xgoto hk hm0
  xrun hk stops ["whnf_core__ns_go", "whnf_core__ns_kw_call"]
  · have hN : BitVec.ofNat 64 x.n = 0#64 := by assumption
    refine exitS_mono (fun m hm => ?_) (hgo _ _ (ConLecheX86.Prove.Kept.TypeGet.n_eq hN hn))
    simp only [Cells, TowerCell, T2MCells, SideCells]
    exact hm
  · have hN : (BitVec.ofNat 64 x.n == 0#64) = false := by assumption
    refine exitS_mono (fun m hm => ?_) (hcall _ _ (ConLecheX86.Prove.Kept.TypeGet.n_ne hN))
    simp only [Cells, TowerCell, T2MCells, SideCells]
    exact hm

set_option maxHeartbeats 4000000 in
/-- **The probe loop at `whnf_core__proj_kw_probe`** (the site's copy of `kr_wcore_get__probe`, without the callee's
pushes): from the `d`-th slot of `h`'s chain, every run reaches the miss head with `rax = 0` and the plain read `0`,
or the hit head with `rax` the plain read, nonzero. -/
theorem probe_proj {T : MachineState → Prop} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.code k)
    (x : Args) (Q : SepProp) (s0 : MachineData)
    (hdi : s0.regs.rdi.toBitVec.toNat = x.h) (hh : x.h < 2 ^ 32) (hsok : SideOK x.t2)
    (hS : RdOK s0.regs.r14.toBitVec 4096) (hT : RdOK x.t2.base (8 * x.t2.slots.length))
    (hs : smallU x.us x.h = true)
    (hmiss : ∀ (va vc vd : UInt64) (fl : StatusFlags) (dm : DataMem), va.toBitVec.toNat = 0 → plain x = 0 →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__proj_kw_miss")
        { s0 with regs := { s0.regs with rax := va, rcx := vc, rdx := vd }, status := fl, dmem := dm }
        (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ Q)))
    (hhit : ∀ (va vc vd : UInt64) (fl : StatusFlags) (dm : DataMem), va.toBitVec.toNat = plain x → plain x ≠ 0 →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__proj_kw_hit")
        { s0 with regs := { s0.regs with rax := va, rcx := vc, rdx := vd }, status := fl, dmem := dm }
        (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ Q))) :
    ∀ (j d : Nat), (SX x.t2).n - d = j → ∀ (va vc vd : UInt64) (fl : StatusFlags) (dm : DataMem),
      vc.toBitVec = x.t2.base →
      va.toBitVec.toNat = 8 * (SX x.t2).walk ((SX x.t2).home x.h) d → d < (SX x.t2).n →
      (SX x.t2).findAux x.h ((SX x.t2).n - d) d = (SX x.t2).find x.h →
      (∀ e, e < d → (SX x.t2).slot ((SX x.t2).walk ((SX x.t2).home x.h) e) ≠ 0#64) →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__proj_kw_probe")
        { s0 with regs := { s0.regs with rax := va, rcx := vc, rdx := vd }, status := fl, dmem := dm }
        (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ Q)) := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
  intro d hj va vc vd fl dm hrcx hrax hd hfind hprev
  refine exit_runs (fun m0 hm0 => ?_)
  simp only [Cells, TowerCell, T2MCells, SideCells] at hm0
  rw [← hrcx] at hm0
  have hT' : RdOK vc.toBitVec (8 * x.t2.slots.length) := by rw [hrcx]; exact hT
  xgoto hk hm0
  have hwl' : (SX x.t2).walk ((SX x.t2).home x.h) d < (SX x.t2).n := XGet.XL.walk_lt _ _ _
  have hwl : (SX x.t2).walk ((SX x.t2).home x.h) d < x.t2.slots.length := by rw [hsok.len]; exact hwl'
  have hi : va.toBitVec.toNat / 8 = (SX x.t2).walk ((SX x.t2).home x.h) d := by omega
  have hnd : (SX x.t2).n - d = ((SX x.t2).n - (d + 1)) + 1 := by omega
  have hsl : x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 =
      (SX x.t2).slot ((SX x.t2).walk ((SX x.t2).home x.h) d) := by
    rw [hi]; rfl
  have hpow : (SX x.t2).n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hsok.lg_le
  xrun hk stops ["whnf_core__proj_kw_probe", "whnf_core__proj_kw_miss", "whnf_core__proj_kw_hit"]
  ·
    have hnz := XGet.XB.ne_of_beq0 (v := x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64) (by assumption)
    have hne := XGet.XB.lo32_of_ne hdi hh (by assumption)
    rw [hsl] at hnz hne
    have hd1 : d + 1 < (SX x.t2).n := by
      refine Nat.lt_of_not_le fun hc => ?_
      obtain ⟨de, hde, hz⟩ := SP.exists_empty hsok ((SX x.t2).home x.h)
      rcases Nat.lt_or_ge de d with h | h
      · exact hprev de h hz
      · have : de = d := by omega
        subst this; exact hnz hz
    refine exitS_mono (fun m hm => ?_)
      (ih ((SX x.t2).n - (d + 1)) (by omega) (d + 1) rfl _ _ _ _ _ hrcx ?_ hd1 ?_ ?_)
    · simp only [Cells, TowerCell, T2MCells, SideCells]
      rw [← hrcx]
      exact hm
    · show ((va.toBitVec + 8#64) &&& BitVec.ofNat 64 (((SX x.t2).n - 1) * 8)).toNat =
        8 * (SX x.t2).walk ((SX x.t2).home x.h) (d + 1)
      rw [XGet.XB.wrap8 (SX x.t2) hrax hwl' hsok.lg_le, XGet.XL.walk_succ]
    · rw [← hfind, hnd, XGet.XL.findAux_next (SX x.t2) hnz hne]
    · intro e he
      rcases Nat.lt_or_ge e d with h | h
      · exact hprev e h
      · have : e = d := by omega
        subst this; exact hnz
  ·
    have hz : (SX x.t2).slot ((SX x.t2).walk ((SX x.t2).home x.h) d) = 0#64 := by rw [← hsl]; assumption
    have hnone : (SX x.t2).find x.h = none := by rw [← hfind, hnd, XGet.XL.findAux_miss (SX x.t2) hz]
    refine exitS_mono (fun m hm => ?_) (hmiss _ _ _ _ _ ?_ ?_)
    · simp only [Cells, TowerCell, T2MCells, SideCells]
      rw [← hrcx]
      exact hm
    · rfl
    · rw [plain_small hs, SideGet.get_none hnone]
  ·
    have hnz := XGet.XB.ne_of_beq0 (v := x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64) (by assumption)
    have hl := XGet.XB.lo32_of_eq hdi hh (by assumption)
    rw [hsl] at hnz hl
    have hsome : (SX x.t2).find x.h = some ((SX x.t2).walk ((SX x.t2).home x.h) d) := by
      rw [← hfind, hnd, XGet.XL.findAux_hit (SX x.t2) hnz hl]
    have hv := SideGet.get_some hsome
    have hnz0 : (BitVec.setWidth 32 (x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 >>> 32) == 0#32) =
      false := by assumption
    have hval : (BitVec.setWidth 64 (BitVec.setWidth 32
        (x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 >>> 32))).toNat = plain x := by
      rw [plain_small hs, hv, ← SideGet.hi32_val, ← hsl, hi_val]
    have hne : plain x ≠ 0 := by
      rw [← hval]; intro h0
      have : BitVec.setWidth 32 (x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 >>> 32) = 0#32 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth] at h0
        rw [BitVec.toNat_zero]
        have := (BitVec.setWidth 32 (x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 >>> 32)).isLt
        omega
      rw [this] at hnz0; exact absurd hnz0 (by decide)
    refine exitS_mono (fun m hm => ?_) (hhit _ _ _ _ _ ?_ hne)
    · simp only [Cells, TowerCell, T2MCells, SideCells]
      rw [← hrcx]
      exact hm
    · exact hval
  ·
    have hnz := XGet.XB.ne_of_beq0 (v := x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64) (by assumption)
    have hl := XGet.XB.lo32_of_eq hdi hh (by assumption)
    rw [hsl] at hnz hl
    have hsome : (SX x.t2).find x.h = some ((SX x.t2).walk ((SX x.t2).home x.h) d) := by
      rw [← hfind, hnd, XGet.XL.findAux_hit (SX x.t2) hnz hl]
    have hv := SideGet.get_some hsome
    have hz0 : BitVec.setWidth 32 (x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 >>> 32) = 0#32 := by
      assumption
    have hval : (BitVec.setWidth 64 (BitVec.setWidth 32
        (x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 >>> 32))).toNat = plain x := by
      rw [plain_small hs, hv, ← SideGet.hi32_val, ← hsl, hi_val]
    refine exitS_mono (fun m hm => ?_) (hmiss _ _ _ _ _ ?_ ?_)
    · simp only [Cells, TowerCell, T2MCells, SideCells]
      rw [← hrcx]
      exact hm
    · show (BitVec.setWidth 64 (BitVec.setWidth 32
        (x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 >>> 32))).toNat = 0
      rw [hz0]; rfl
    · rw [← hval, hz0]; rfl

set_option maxHeartbeats 2000000 in
/-- **The T2M arm at `whnf_core__proj_kw_t2m`**: the home slot of `h` (`rax`) and T2M's base (`rcx`), then the
probe loop (`probe_proj`). -/
theorem t2m_proj {T : MachineState → Prop} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.code k)
    (x : Args) (Q : SepProp) (s0 : MachineData)
    (hdi : s0.regs.rdi.toBitVec.toNat = x.h) (hh : x.h < 2 ^ 32) (hsok : SideOK x.t2)
    (hS : RdOK s0.regs.r14.toBitVec 4096) (hT : RdOK x.t2.base (8 * x.t2.slots.length))
    (hs : smallU x.us x.h = true)
    (hmiss : ∀ (va vc vd : UInt64) (fl : StatusFlags) (dm : DataMem), va.toBitVec.toNat = 0 → plain x = 0 →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__proj_kw_miss")
        { s0 with regs := { s0.regs with rax := va, rcx := vc, rdx := vd }, status := fl, dmem := dm }
        (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ Q)))
    (hhit : ∀ (va vc vd : UInt64) (fl : StatusFlags) (dm : DataMem), va.toBitVec.toNat = plain x → plain x ≠ 0 →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__proj_kw_hit")
        { s0 with regs := { s0.regs with rax := va, rcx := vc, rdx := vd }, status := fl, dmem := dm }
        (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ Q))) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__proj_kw_t2m") s0
      (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ Q)) := by
  refine exit_runs (fun m0 hm0 => ?_)
  simp only [Cells, TowerCell, T2MCells, SideCells] at hm0
  xgoto hk hm0
  have hr0 := XGet.XB.rax0 (SX x.t2) hdi hsok.lg_pos hsok.lg_le
  have hf0 : (SX x.t2).findAux x.h ((SX x.t2).n - 0) 0 = (SX x.t2).find x.h := by rw [Nat.sub_zero]; rfl
  xrun hk stops ["whnf_core__proj_kw_probe"]
  refine exitS_mono (fun m hm => ?_)
    (probe_proj hk x Q s0 hdi hh hsok hS hT hs hmiss hhit _ 0 rfl _ _ _ _ _ rfl hr0 (Nat.two_pow_pos _) hf0
      (fun e he => absurd he (Nat.not_lt_zero e)))
  simp only [Cells, TowerCell, T2MCells, SideCells]
  exact hm

set_option maxHeartbeats 2000000 in
/-- **The miss head `whnf_core__proj_kw_miss`**: outside a phase (`S_OVL_N = 0`) on to the site's miss target `whnf_core__proj_go`;
inside one on to `whnf_core__proj_kw_call` (the call of `kr_wcore_get`). -/
theorem miss_proj {T : MachineState → Prop} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.code k)
    (x : Args) (Q : SepProp) (s0 : MachineData) (hS : RdOK s0.regs.r14.toBitVec 4096) (hn : x.n < 2 ^ 64)
    (hgo : ∀ (fl : StatusFlags) (dm : DataMem), x.n = 0 →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__proj_go") { s0 with status := fl, dmem := dm }
        (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ Q)))
    (hcall : ∀ (fl : StatusFlags) (dm : DataMem), x.n ≠ 0 →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__proj_kw_call")
        { s0 with status := fl, dmem := dm }
        (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ Q))) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__proj_kw_miss") s0
      (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ Q)) := by
  refine exit_runs (fun m0 hm0 => ?_)
  simp only [Cells, TowerCell, T2MCells, SideCells] at hm0
  xgoto hk hm0
  xrun hk stops ["whnf_core__proj_go", "whnf_core__proj_kw_call"]
  · have hN : BitVec.ofNat 64 x.n = 0#64 := by assumption
    refine exitS_mono (fun m hm => ?_) (hgo _ _ (ConLecheX86.Prove.Kept.TypeGet.n_eq hN hn))
    simp only [Cells, TowerCell, T2MCells, SideCells]
    exact hm
  · have hN : (BitVec.ofNat 64 x.n == 0#64) = false := by assumption
    refine exitS_mono (fun m hm => ?_) (hcall _ _ (ConLecheX86.Prove.Kept.TypeGet.n_ne hN))
    simp only [Cells, TowerCell, T2MCells, SideCells]
    exact hm

end ConLecheX86.F2.Prove.Kept.WcoreGet.InPlace
